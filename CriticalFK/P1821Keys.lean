import CriticalFK.P874Keys
import CriticalFK.P1483Names

/-! P1821: the key of a caller names its address: if along an address all callers have a boundary and a step, then no caller
at any other address has the same key. The slot at which the first step starts belongs to no child. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1821
open I01 S48 S03

section one
variable {k : ℕ} {x : FiniteSample k}

theorem event_slot {z : PeelState (ST1.representative x.1.1)} {a} (h : IsPeelEvent x z a) :
    ∃ v ∈ z.disk.boundary, ∀ d ∈ P913.rg a.child ∪ P913.rg a.after.disk, sideNumber d ≠ v := by
  refine ⟨z.frame.active, P874.active_boundary h.1, ?_⟩
  obtain ⟨hz, -, -, -, h⟩ := h
  rcases a with ⟨st, ins, C, E⟩
  rcases st with ⟨s, j⟩ | ⟨s, runs⟩ <;> cases ins <;> try contradiction
  · obtain ⟨-, -, -, hB, -⟩ := h
    split_ifs at hB with hs
    · exact (P874.bridge_split hz hB).slot
    · exact (P874.bridge_split hz hB).symm.slot
  · obtain ⟨-, -, hF, -⟩ := h
    obtain ⟨-, -, -, e, ⟨-, -, -, hr⟩, hD, hE, -⟩ := hF
    rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩) h
    · rw [hD, ← hr] at h
      simpa using e.injective (hz.1 (P656.sideNumber_injective h))
    · rw [hE, ← hr] at h
      simpa using e.injective (hz.1 (P656.sideNumber_injective h))

/-- **A slot of the rim which no child has.** -/
theorem lost_slot (c : FanCaller (ST1.representative x.1.1)) (hc : callerTrace x c ≠ []) :
    ∃ v ∈ c.disk.boundary, ∀ d ∈ callerChildren x c, ∀ e ∈ P913.rg d.disk, sideNumber e ≠ v := by
  cases ht : c.target x with
  | none => exact absurd (by simp [callerTrace, ht]) hc
  | some t =>
    set z : PeelState (ST1.representative x.1.1) := ⟨c.disk, frameAt c.disk.boundary c.sourceIndex (c.disk.boundary.idxOf t)⟩ with hz
    have he : callerTrace x c = peelTrace x (6 * (k + 1) + 1) z := by simp [callerTrace, ht, routeTrace, hz]
    cases hn : nextPeel x z with
    | none => exact absurd (by rw [he]; simp [peelTrace, hn]) hc
    | some b =>
      obtain ⟨v, hv, h1⟩ := event_slot (P656.nextPeel_some hn)
      obtain ⟨-, i2, i3⟩ := P913.trace_split (x := x) (6 * (k + 1)) b.after
      have hf := P656.finalState_succ x (6 * (k + 1)) z hn
      have ht' : callerTrace x c = b :: peelTrace x (6 * (k + 1)) b.after := by rw [he]; simp [peelTrace, hn]
      refine ⟨v, hv, fun d hd e hde => ?_⟩
      simp only [callerChildren, List.mem_mergeSort, List.mem_append, List.mem_map, Option.mem_toList] at hd
      rcases hd with ⟨a, ha, rfl⟩ | hd
      · rw [P505.detachedCaller_disk] at hde
        rw [ht'] at ha
        rcases List.mem_cons.1 ha with rfl | ha
        · exact h1 e (.inl hde)
        · exact h1 e (.inr ((i2 a ha).1 hde))
      · have hterm : d.disk = (P656.finalState x (6 * (k + 1) + 1) z).disk := by
          unfold P656.finalState
          rw [← he]
          unfold terminalCaller at hd
          simp only [ht, bind, Option.bind] at hd
          split_ifs at hd
          cases hd
          cases (callerTrace x c).getLast? <;> rfl
        rw [hterm, hf] at hde
        exact h1 e (.inr (i3 hde))

/-- All callers along an address have a boundary and a step. -/
def Along (x : FiniteSample k) (c : FanCaller (ST1.representative x.1.1)) (b : List ℕ) : Prop :=
  ∀ A, A <+: b → ∃ e, descendCaller x c A = some e ∧ 0 < e.disk.filling.1 ∧ callerTrace x e ≠ []

theorem descend_key (b : List ℕ) : ∀ (b' : List ℕ) {c d d' : FanCaller (ST1.representative x.1.1)}, Along x c b →
    descendCaller x c b = some d → descendCaller x c b' = some d' → d.disk.key = d'.disk.key → b = b' := by
  have down : ∀ {c d : FanCaller (ST1.representative x.1.1)} {i : ℕ} {l : List ℕ}, callerTrace x c ≠ [] →
      descendCaller x c (i :: l) = some d → c.disk.key ≠ d.disk.key := by
    intro c d i l hc h
    obtain ⟨e, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨v, hv, h3⟩ := lost_slot c hc
    exact P874.key_ne hv fun q hq => h3 e (List.mem_of_getElem? h1) q (P913.descend_subset l h2 hq)
  induction b with
  | nil =>
    intro b' c d d' hk h h' hkey
    cases Option.some.inj h
    cases b' with
    | nil => rfl
    | cons i l =>
      obtain ⟨e, h1, -, h2⟩ := hk [] List.prefix_rfl
      cases Option.some.inj h1
      exact absurd hkey (down h2 h')
  | cons i b ih =>
    intro b' c d d' hk h h' hkey
    cases b' with
    | nil =>
      cases Option.some.inj h'
      obtain ⟨e, h1, -, h2⟩ := hk [] List.nil_prefix
      cases Option.some.inj h1
      exact absurd hkey.symm (down h2 h)
    | cons i' b' =>
      obtain ⟨e, h1, h2⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨e', h3, h4⟩ := Option.bind_eq_some_iff.1 h'
      by_cases hi : i = i'
      · subst hi
        cases h1.symm.trans h3
        rw [ih b' (fun A hA => ?_) h2 h4 hkey]
        have h5 := hk (i :: A) ((List.prefix_cons_inj i).2 hA)
        simpa only [descendCaller, h1, Option.bind_some] using h5
      · obtain ⟨f, h5, h6, -⟩ := hk (i :: b) List.prefix_rfl
        cases h.symm.trans h5
        exact absurd hkey (P874.key_ne_of_disjoint h6
          (Disjoint.mono (P913.descend_subset b h2) (P913.descend_subset b' h4) (P913.children_apart hi h1 h3)))

end one

/-- **The key names the address.** -/
theorem key_inj {x : PalmSample} {s s' : Bool} {b b' : List ℕ} {d d'}
    (hk : ∀ A, A <+: b → ∃ e, finiteCaller x (sideAddress s A) = some e ∧ 0 < e.disk.filling.1 ∧ callerTrace x.2.1 e ≠ [])
    (h : finiteCaller x (sideAddress s b) = some d) (h' : finiteCaller x (sideAddress s' b') = some d') (hkey : d.disk.key = d'.disk.key) :
    s = s' ∧ b = b' := by
  obtain ⟨pair, hp, h1⟩ := P1483.finite_root h
  obtain ⟨pair', hp', h2⟩ := P1483.finite_root h'
  cases hp.symm.trans hp'
  have h3 := (P874.central_split x hp).1
  by_cases hs : s = s'
  · subst hs
    refine ⟨rfl, descend_key b b' (fun A hA => ?_) h1 h2 hkey⟩
    obtain ⟨e, h4, h5⟩ := hk A hA
    obtain ⟨pair', hp', h6⟩ := P1483.finite_root h4
    cases hp.symm.trans hp'
    exact ⟨e, h6, h5⟩
  · obtain ⟨e, h6, h7, -⟩ := hk b List.prefix_rfl
    cases h.symm.trans h6
    have h4 := P913.descend_subset b h1
    have h5 := P913.descend_subset b' h2
    refine absurd hkey (P874.key_ne_of_disjoint h7 ?_)
    cases s <;> cases s' <;> first | exact absurd rfl hs | skip
    · exact Disjoint.mono h4 h5 h3
    · exact Disjoint.mono h4 h5 h3.symm

end CriticalFK.P1821
#print axioms CriticalFK.P1821.key_inj
