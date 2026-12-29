import CriticalFK.P656Trace
import CriticalFK.P505Incidence

/-! P913: callers of the finite fan at two different addresses of the same length have no common dart. This holds for every
input; no almost sure statement is used. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P913
open I01

variable {k : ℕ} {x : FiniteSample k}

/-- The Tutte darts of an embedded disk. -/
abbrev rg {n : ℕ+} {M : ST1.Decorated n} (D : EmbeddedDisk M) : Set (S03.TutteSide M) := range D.dart

theorem bridge_split {z : PeelState (ST1.representative x.1.1)} {D E} (hz : Function.Injective z.disk.dart)
    (h : EmbeddedBridge z D E) : rg D ⊆ rg z.disk ∧ rg E ⊆ rg z.disk ∧ Disjoint (rg D) (rg E) := by
  obtain ⟨e, -, hD, hE, -⟩ := h
  refine ⟨?_, ?_, disjoint_left.2 ?_⟩
  · rintro _ ⟨a, rfl⟩; exact ⟨_, (hD a).symm⟩
  · rintro _ ⟨a, rfl⟩; exact ⟨_, (hE a).symm⟩
  · rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    rw [hD, hE] at hb
    simpa using e.injective (hz hb)

theorem event_split {z : PeelState (ST1.representative x.1.1)} {a} (h : IsPeelEvent x z a) :
    rg a.child ⊆ rg z.disk ∧ rg a.after.disk ⊆ rg z.disk ∧ Disjoint (rg a.child) (rg a.after.disk) := by
  obtain ⟨hz, -, -, -, h⟩ := h
  rcases a with ⟨s, ins, C, E⟩
  rcases s with ⟨s, j⟩ | ⟨s, runs⟩ <;> cases ins <;> try contradiction
  · obtain ⟨-, -, -, hB, -⟩ := h
    split_ifs at hB
    · exact bridge_split hz.1 hB
    · obtain ⟨h1, h2, h3⟩ := bridge_split hz.1 hB
      exact ⟨h2, h1, h3.symm⟩
  · obtain ⟨-, -, hF, -⟩ := h
    obtain ⟨-, -, -, e, -, hD, hE, -⟩ := hF
    refine ⟨?_, ?_, disjoint_left.2 ?_⟩
    · rintro _ ⟨a, rfl⟩; exact ⟨_, (hD a).symm⟩
    · rintro _ ⟨a, rfl⟩; exact ⟨_, (hE a).symm⟩
    · rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
      have hb' := (hD a).symm.trans (hb.symm.trans (hE b))
      simpa using e.injective (hz.1 hb')

theorem trace_split (fuel : ℕ) (z : PeelState (ST1.representative x.1.1)) :
    (peelTrace x fuel z).Pairwise (fun a b => Disjoint (rg a.child) (rg b.child)) ∧
    (∀ a ∈ peelTrace x fuel z, rg a.child ⊆ rg z.disk ∧
      Disjoint (rg a.child) (rg (P656.finalState x fuel z).disk)) ∧
    rg (P656.finalState x fuel z).disk ⊆ rg z.disk := by
  induction fuel generalizing z with
  | zero => simp [peelTrace, P656.finalState]
  | succ fuel ih =>
    cases hn : nextPeel x z with
    | none => simp [peelTrace, hn, P656.finalState]
    | some b =>
      obtain ⟨h1, h2, h3⟩ := event_split (P656.nextPeel_some hn)
      obtain ⟨i1, i2, i3⟩ := ih b.after
      rw [P656.finalState_succ x fuel z hn]
      simp only [peelTrace, hn, List.pairwise_cons, List.mem_cons, forall_eq_or_imp]
      exact ⟨⟨fun a ha => h3.mono_right (i2 a ha).1, i1⟩,
        ⟨⟨h1, h3.mono_right i3⟩, fun a ha => ⟨(i2 a ha).1.trans h2, (i2 a ha).2⟩⟩, i3.trans h2⟩

/-- Darts of the disks of two callers are disjoint. -/
def Apart (c d : FanCaller (ST1.representative x.1.1)) : Prop := Disjoint (rg c.disk) (rg d.disk)

theorem children_split (c : FanCaller (ST1.representative x.1.1)) :
    (callerChildren x c).Pairwise Apart ∧ ∀ d ∈ callerChildren x c, rg d.disk ⊆ rg c.disk := by
  have key : (((callerTrace x c).map (detachedCaller x c)) ++ (terminalCaller x c).toList).Pairwise Apart ∧
      ∀ d ∈ ((callerTrace x c).map (detachedCaller x c)) ++ (terminalCaller x c).toList, rg d.disk ⊆ rg c.disk := by
    cases ht : c.target x with
    | none =>
      have h1 : callerTrace x c = [] := by simp [callerTrace, ht]
      have h2 : terminalCaller x c = none := by simp [terminalCaller, ht]
      simp [h1, h2]
    | some t =>
      obtain ⟨h1, h2, h3⟩ := trace_split (x := x) (6 * (k + 1) + 1)
        ⟨c.disk, frameAt c.disk.boundary c.sourceIndex (c.disk.boundary.idxOf t)⟩
      have he : callerTrace x c = peelTrace x (6 * (k + 1) + 1)
          ⟨c.disk, frameAt c.disk.boundary c.sourceIndex (c.disk.boundary.idxOf t)⟩ := by
        simp [callerTrace, ht, routeTrace]
      rw [← he] at h1 h2
      have hterm : ∀ d, terminalCaller x c = some d → d.disk = (P656.finalState x (6 * (k + 1) + 1)
          ⟨c.disk, frameAt c.disk.boundary c.sourceIndex (c.disk.boundary.idxOf t)⟩).disk := by
        intro d hd
        unfold P656.finalState
        rw [← he]
        unfold terminalCaller at hd
        simp only [ht, bind, Option.bind] at hd
        split_ifs at hd
        cases hd
        cases (callerTrace x c).getLast? <;> rfl
      refine ⟨List.pairwise_append.2 ⟨?_, ?_, ?_⟩, ?_⟩
      · rw [List.pairwise_map]
        refine h1.imp fun {a b} hab => ?_
        simpa only [Apart, P505.detachedCaller_disk] using hab
      · cases terminalCaller x c <;> simp
      · intro d hd e he'
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hd
        have := hterm e (Option.mem_toList.1 he')
        simpa only [Apart, P505.detachedCaller_disk, this] using (h2 a ha).2
      · intro d hd
        rcases List.mem_append.1 hd with hd | hd
        · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hd
          rw [P505.detachedCaller_disk]
          exact (h2 a ha).1
        · rw [hterm d (Option.mem_toList.1 hd)]
          exact h3
  have hp : (callerChildren x c).Perm
      (((callerTrace x c).map (detachedCaller x c)) ++ (terminalCaller x c).toList) := List.mergeSort_perm _ _
  exact ⟨(hp.pairwise_iff fun {a b} (h : Apart a b) => Disjoint.symm h).2 key.1,
    fun d hd => key.2 d (hp.mem_iff.1 hd)⟩

theorem descend_subset (a : List ℕ) {c d : FanCaller (ST1.representative x.1.1)}
    (h : descendCaller x c a = some d) : rg d.disk ⊆ rg c.disk := by
  induction a generalizing c with
  | nil => cases h; exact subset_rfl
  | cons i a ih =>
    simp only [descendCaller, Option.bind_eq_some_iff] at h
    obtain ⟨e, he, h⟩ := h
    exact (ih h).trans ((children_split c).2 e (List.mem_of_getElem? he))

theorem children_apart {c d e : FanCaller (ST1.representative x.1.1)} {i j : ℕ} (hij : i ≠ j)
    (hd : (callerChildren x c)[i]? = some d) (he : (callerChildren x c)[j]? = some e) : Apart d e := by
  have hp := List.pairwise_iff_getElem.1 (children_split c).1
  obtain ⟨hi, hi'⟩ := List.getElem?_eq_some_iff.1 hd
  obtain ⟨hj, hj'⟩ := List.getElem?_eq_some_iff.1 he
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · have := hp i j hi hj h
    rwa [hi', hj'] at this
  · have := hp j i hj hi h
    rw [hi', hj'] at this
    exact Disjoint.symm this

theorem descend_apart (a : List ℕ) : ∀ (b : List ℕ) {c d e : FanCaller (ST1.representative x.1.1)},
    a.length = b.length → a ≠ b → descendCaller x c a = some d → descendCaller x c b = some e → Apart d e := by
  induction a with
  | nil =>
    intro b c d e hl hn
    exact (hn (List.length_eq_zero_iff.1 hl.symm).symm).elim
  | cons i a ih =>
    intro b c d e hl hn hd he
    cases b with
    | nil => simp at hl
    | cons j b =>
      simp only [descendCaller, Option.bind_eq_some_iff] at hd he
      obtain ⟨d', hd', hd⟩ := hd
      obtain ⟨e', he', he⟩ := he
      by_cases hij : i = j
      · subst j
        have : d' = e' := Option.some.inj (hd'.symm.trans he')
        subst e'
        exact ih b (by simpa using hl) (fun h => hn (by rw [h])) hd he
      · exact Disjoint.mono (descend_subset a hd) (descend_subset b he) (children_apart hij hd' he')

#print axioms descend_apart
end CriticalFK.P913
