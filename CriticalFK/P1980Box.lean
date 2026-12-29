import CriticalFK.P1893Tree
import CriticalFK.P1973Mass

/-! P1980: finite boxes of seeds, and: a chain of admissible steps on fillings is the trace of a caller for all tapes in a box. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P1980
open I01 S03 S08 S48 P490 P656 P659 F14 P952 P1595

/-- Finitely many seeds with names in S, each in a set of positive mass, are enough for Φ. -/
def Boxable (S : Set SeedKey) (Φ : Seeds → Prop) : Prop :=
  ∃ (Q : Finset SeedKey) (I : SeedKey → Set ℝ), (↑Q ⊆ S) ∧ (∀ q ∈ Q, MeasurableSet (I q) ∧ seedLaw (I q) ≠ 0) ∧
    ∀ u : Seeds, (∀ q ∈ Q, u q ∈ I q) → Φ u

theorem Boxable.triv {S : Set SeedKey} {Φ : Seeds → Prop} (h : ∀ u, Φ u) : Boxable S Φ :=
  ⟨∅, fun _ => univ, by simp, by simp, fun u _ => h u⟩

theorem Boxable.mono {S S' : Set SeedKey} {Φ Ψ : Seeds → Prop} (h : Boxable S Φ) (hS : S ⊆ S') (hΦ : ∀ u, Φ u → Ψ u) :
    Boxable S' Ψ := by
  obtain ⟨Q, I, h1, h2, h3⟩ := h
  exact ⟨Q, I, h1.trans hS, h2, fun u hu => hΦ u (h3 u hu)⟩

theorem Boxable.one {q : SeedKey} {J : Set ℝ} (hJ : MeasurableSet J) (h0 : seedLaw J ≠ 0) : Boxable {q} fun u => u q ∈ J :=
  ⟨{q}, fun _ => J, by simp, fun _ _ => ⟨hJ, h0⟩, fun u hu => hu q (by simp)⟩

theorem Boxable.and {S S' : Set SeedKey} {Φ Ψ : Seeds → Prop} (h : Boxable S Φ) (h' : Boxable S' Ψ) (hd : Disjoint S S') :
    Boxable (S ∪ S') fun u => Φ u ∧ Ψ u := by
  obtain ⟨Q, I, h1, h2, h3⟩ := h
  obtain ⟨Q', I', h1', h2', h3'⟩ := h'
  have hn : ∀ q ∈ Q', q ∉ Q := fun q hq hq' => Set.disjoint_left.1 hd (h1 hq') (h1' hq)
  refine ⟨Q ∪ Q', fun q => if q ∈ Q then I q else I' q, ?_, fun q hq => ?_, fun u hu => ⟨h3 u fun q hq => ?_, h3' u fun q hq => ?_⟩⟩
  · rw [Finset.coe_union]; exact union_subset_union h1 h1'
  · by_cases hh : q ∈ Q
    · simpa only [hh, ite_true] using h2 q hh
    · simpa only [hh, ite_false] using h2' q ((Finset.mem_union.1 hq).resolve_left hh)
  · simpa only [hq, ite_true] using hu q (Finset.mem_union_left _ hq)
  · simpa only [hn q hq, ite_false] using hu q (Finset.mem_union_right _ hq)

theorem Boxable.all {ι : Type*} (T : Finset ι) (S : ι → Set SeedKey) (Φ : ι → Seeds → Prop)
    (hd : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (S i) (S j)) (h : ∀ i ∈ T, Boxable (S i) (Φ i)) :
    Boxable (⋃ i ∈ T, S i) fun u => ∀ i ∈ T, Φ i u := by
  induction T using Finset.induction_on with
  | empty => exact .triv (by simp)
  | insert a T ha ih =>
    have h1 := (h a (Finset.mem_insert_self a T)).and (ih (fun i hi j hj => hd i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))
      fun i hi => h i (Finset.mem_insert_of_mem hi)) (by
        simp only [Set.disjoint_iUnion_right]
        exact fun i hi => hd a (Finset.mem_insert_self a T) i (Finset.mem_insert_of_mem hi) fun hh => ha (hh ▸ hi))
    refine h1.mono (by rw [Finset.set_biUnion_insert]) fun u hu i hi => ?_
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact hu.1
    · exact hu.2 i hi

/-- A box has positive mass. -/
theorem Boxable.mass {S : Set SeedKey} {Φ : Seeds → Prop} (h : Boxable S Φ) :
    ∃ B : Set Seeds, MeasurableSet B ∧ seedsLaw B ≠ 0 ∧ ∀ u ∈ B, Φ u := by
  obtain ⟨Q, I, h1, h2, h3⟩ := h
  refine ⟨{u | ∀ i : Q, u i.1 ∈ I i.1}, ?_, ?_, fun u hu => h3 u fun q hq => hu ⟨q, hq⟩⟩
  · rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurable_pi_apply _ (h2 i.1 i.2).1
  · rw [P1302.seeds_box (fun i : Q => i.1) Subtype.val_injective _ fun i => (h2 i.1 i.2).1]
    exact Finset.prod_ne_zero_iff.2 fun i _ => (h2 i.1 i.2).2

theorem Boxable.exists {S : Set SeedKey} {Φ : Seeds → Prop} (h : Boxable S Φ) : ∃ u, Φ u := by
  obtain ⟨B, -, h2, h3⟩ := h.mass
  obtain ⟨u, hu⟩ := nonempty_of_measure_ne_zero h2
  exact ⟨u, h3 u hu⟩

/-- The names of the loops with a dart in S. -/
def lk {n : ℕ+} {M : ST1.Decorated n} (S : Set (TutteSide M)) : Set SeedKey := {q | ∃ t, Sum.inl t ∈ S ∧ q = (0, [], physicalLoopKey M t)}

theorem lk_mono {n : ℕ+} {M : ST1.Decorated n} {S S' : Set (TutteSide M)} (h : S ⊆ S') : lk S ⊆ lk S' := by
  rintro _ ⟨t, ht, rfl⟩; exact ⟨t, h ht, rfl⟩

theorem lk_disj {n : ℕ+} {M : ST1.Decorated n} {S S' : Set (TutteSide M)} (hS : Whole S) (h : Disjoint S S') : Disjoint (lk S) (lk S') := by
  rw [Set.disjoint_left]
  rintro _ ⟨t, ht, rfl⟩ ⟨t', ht', he⟩
  exact Set.disjoint_left.1 h (hS t t' ht (congrArg (fun q : SeedKey => q.2.2) he)) ht'

variable {k : ℕ} {y : ST1.Sample (ST4.size k)}

theorem fit_ne (a : Step) : MeasurableSet {c : ℝ | P480.Fits (P952.sideOf c) a} ∧ seedLaw {c : ℝ | P480.Fits (P952.sideOf c) a} ≠ 0 := by
  have h : seedLaw {c : ℝ | P480.Fits (P952.sideOf c) a} = (volume : Measure unitInterval) (P480.fitSet a) := P952.side_fair {s | P480.Fits s a}
  refine ⟨P952.sideOf_measurable (.of_discrete : MeasurableSet {s | P480.Fits s a}), ?_⟩
  rw [h]
  cases a with
  | bridge s j => rw [P480.fit_bridge]; exact one_ne_zero
  | face s runs => rw [P480.fit_face]; simp

/-- **A chain of steps on fillings is a trace**, for all tapes in a box of coins. -/
theorem trace_box (w : List Step) : ∀ (z : PeelState (ST1.representative y.1)) (E : Filling)
    (r : DiskDart E.2 ≃ DiskDart z.disk.filling.2) (l : List Filling), z.Valid → Located z.disk → Rooted z E r →
    P480.FRun E z.frame.lengths w l → ∃ tr : List (PeelEvent (ST1.representative y.1)),
      tr.map (·.step) = w ∧ tr.map (·.child.filling) ++ [restOf tr E] = l ∧
      Boxable (lk (range z.disk.dart) \ {q | ∃ e ∈ tr, q ∈ lk (range e.child.dart)})
        fun u => ∀ fuel, w.length ≤ fuel → (peelTrace (k:=k) (y,u) fuel z).take w.length = tr := by
  induction w with
  | nil =>
    intro z E r l _ _ _ h
    cases h
    exact ⟨[], rfl, rfl, .triv fun u fuel _ => by simp⟩
  | cons a w ih =>
    intro z E r l hv hz hr h
    cases h with
    | step _ _ c _ _ l C F hD hc hA hrun =>
    obtain ⟨hm, h0⟩ := fit_ne a
    obtain ⟨ρ, hρ⟩ := nonempty_of_measure_ne_zero h0
    obtain ⟨e, he⟩ : ∃ e, nextPeel (k:=k) (y, fun _ => ρ) z = some e := by
      by_contra hno
      have hn : nextPeel (k:=k) (y, fun _ => ρ) z = none := by
        cases hh : nextPeel (k:=k) (y, fun _ => ρ) z with
        | none => rfl
        | some e => exact (hno ⟨e, hh⟩).elim
      have := P952.halt_dir (x := (y, fun _ => ρ)) hv hz.toPlaced hr hn a C F hA hρ
      rw [hc] at this; cases this
    have hev := P656.nextPeel_some he
    obtain ⟨L⟩ := event_lift hr hev
    obtain ⟨h1, h2, h3⟩ := P480.FAttach.unique hD ⟨_, _, rfl, rfl, L.attach⟩ hA (event_fits hz hr hev) hρ
      (by rw [hev.2.2.2.1]; exact Option.some_ne_none _) (by rw [hc]; exact Option.some_ne_none _)
    change e.child.filling = C at h2
    have hlen : e.after.frame.lengths = c := by
      have := hev.2.2.2.1
      rw [h1, hc] at this
      exact (Option.some.inj this).symm
    obtain ⟨hl1, hl2⟩ := event_located hz hev
    rw [← h3, ← hlen] at hrun
    obtain ⟨tr, t1, t2, t3⟩ := ih e.after L.filling L.rootMap l hev.2.1 hl2 L.rooted hrun
    have hnext : ∀ u : Seeds, P480.Fits (dirOf u (loopAt ⟨E, z.disk.dart ∘ r⟩)) a → nextPeel (k:=k) (y,u) z = some e :=
      fun u hu => P1973.next_fits hz hr he (by rw [h1]; exact hu)
    obtain ⟨⟨f, -, hf⟩, ⟨g, -, hg⟩⟩ := event_sub hev
    have hsub1 : range e.child.dart ⊆ range z.disk.dart := by rintro _ ⟨b, rfl⟩; rw [hf]; exact ⟨_, rfl⟩
    have hsub2 : range e.after.disk.dart ⊆ range z.disk.dart := by rintro _ ⟨b, rfl⟩; rw [hg]; exact ⟨_, rfl⟩
    have hdis : Disjoint (range e.after.disk.dart) (range e.child.dart) := by
      rw [Set.disjoint_left]
      rintro _ ⟨b, rfl⟩ ⟨b', hb'⟩
      exact (P804.event_images hev).1 b' b hb'
    have htr : ∀ e' ∈ tr, range e'.child.dart ⊆ range e.after.disk.dart := by
      obtain ⟨u, hu⟩ := t3.exists
      intro e' he'
      rw [← hu w.length le_rfl] at he'
      rintro _ ⟨b, rfl⟩
      obtain ⟨c, hc⟩ := P804.trace_child_sub _ (List.mem_of_mem_take he') b
      exact ⟨c, hc.symm⟩
    have hrest : restOf (e :: tr) E = restOf tr L.filling := by
      have hp : e.after.pointedDisk.filling = L.filling := P1713.pointed_eq hev.2.1 L.rooted
      simp only [restOf, List.getLast?_cons, Option.map_some, Option.getD_some]
      cases hg : tr.getLast? with
      | none => simpa [hg] using hp
      | some b => simp
    have hS : lk (range e.after.disk.dart) \ {q | ∃ e' ∈ tr, q ∈ lk (range e'.child.dart)} ⊆
        lk (range z.disk.dart) \ {q | ∃ e' ∈ e :: tr, q ∈ lk (range e'.child.dart)} := by
      rintro q ⟨q1, q2⟩
      refine ⟨lk_mono hsub2 q1, ?_⟩
      rintro ⟨e', he', hq⟩
      rcases List.mem_cons.1 he' with rfl | he'
      · exact Set.disjoint_left.1 (lk_disj (located_wholeSet hl2) hdis) q1 hq
      · exact q2 ⟨e', he', hq⟩
    have hgo : ∀ u : Seeds, P480.Fits (dirOf u (loopAt ⟨E, z.disk.dart ∘ r⟩)) a →
        (∀ fuel, w.length ≤ fuel → (peelTrace (k:=k) (y,u) fuel e.after).take w.length = tr) →
        ∀ fuel, (a :: w).length ≤ fuel → (peelTrace (k:=k) (y,u) fuel z).take (a :: w).length = e :: tr := by
      intro u hu ht fuel hfuel
      obtain ⟨fuel, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by simp at hfuel; omega⟩
      simp only [peelTrace, hnext u hu, List.length_cons, List.take_succ_cons]
      rw [ht fuel (by simpa using hfuel)]
    refine ⟨e :: tr, by simp [h1, t1], by rw [hrest, List.map_cons, List.cons_append, t2, h2], ?_⟩
    cases a with
    | bridge s j => exact t3.mono hS fun u hu => hgo u trivial hu
    | face s runs =>
      obtain ⟨F', r', hcut, -⟩ := event_cut (x := (y, fun _ => ρ)) hr hev
      rw [h1] at hcut
      obtain ⟨d, d1, d2, d3, d4⟩ := hcut.ring (hv.1.comp r.injective)
      obtain ⟨t, ht⟩ := (hz.cross _).1 ((hr.1.choose_spec.2.2.2.1 d).1 d2)
      have ht' : (z.disk.dart ∘ r) d = Sum.inl t := ht
      dsimp only at d1 d3 d4
      rw [ht'] at d1 d3 d4
      rw [rng_comp] at d4
      have hk : ((0, [], loopAt ⟨E, z.disk.dart ∘ r⟩) : SeedKey) = (0, [], physicalLoopKey (ST1.representative y.1) t) := by rw [d1]; rfl
      have hnot : ∀ (D : EmbeddedDisk (ST1.representative y.1)), Located D → Sum.inl t ∉ range D.dart →
          ((0, [], loopAt ⟨E, z.disk.dart ∘ r⟩) : SeedKey) ∉ lk (range D.dart) := by
        rintro D hD hn ⟨t', ht', he'⟩
        rw [hk] at he'
        exact hn (located_wholeSet hD t' t ht' (congrArg (fun q : SeedKey => q.2.2) he').symm)
      have hb := (Boxable.one (q := (0, [], loopAt ⟨E, z.disk.dart ∘ r⟩)) hm h0).and t3 (by
        rw [Set.disjoint_singleton_left]
        exact fun hh => hnot _ hl2 d4 hh.1)
      refine hb.mono (union_subset ?_ hS) fun u hu => hgo u hu.1 hu.2
      rw [Set.singleton_subset_iff]
      refine ⟨⟨t, ⟨r d, ht⟩, hk⟩, ?_⟩
      rintro ⟨e', he', hq⟩
      rcases List.mem_cons.1 he' with rfl | he'
      · exact hnot _ hl1 d3 hq
      · exact hnot _ hl2 d4 (lk_mono (htr e' he') hq)

end CriticalFK.P1980
