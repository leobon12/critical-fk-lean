import CriticalFK.P1103Plan
import CriticalFK.P203SignedRestriction
import CriticalFK.P203WallMeasurable
import CriticalFK.P38JordanBoundary

/-! Merging compatible lists of signed walls into one list: a slot of the
list number n is kept only when its wall occurs in no earlier list. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal

namespace CriticalFK.P1149
open S10 P1023 P1103

/-- Distinct slots carry distinct loops. -/
def DistinctLoops (S : WallSystem) : Prop :=
  ∀ n m W V, S n = some W → S m = some V → W.loop = V.loop → n = m

theorem wallCounting_apply {S : WallSystem} (hS : DistinctLoops S)
    {E : Set S10.Wall} (hE : MeasurableSet E) :
    P203.wallCounting S E =
      ∑' W : S10.Wall, if Occurs S W ∧ W ∈ E then (1 : ℝ≥0∞) else 0 := by
  let f : {n : ℕ // (S n).isSome} → {W : S10.Wall | Occurs S W} :=
    fun n => ⟨(S n).get n.property, n, (Option.some_get _).symm⟩
  have hf : Function.Bijective f := by
    constructor
    · intro n m he
      apply Subtype.ext
      refine hS n m _ _ (Option.some_get n.property).symm (Option.some_get m.property).symm ?_
      exact congrArg (fun W : {W : S10.Wall | Occurs S W} => W.val.loop) he
    · rintro ⟨W, n, hn⟩
      exact ⟨⟨n, by simp [hn]⟩, Subtype.ext (by simp [f, hn])⟩
  rw [P203.wallCounting_eq_sum, Measure.sum_apply _ hE]
  have h1 : (∑' n : {n : ℕ // (S n).isSome},
      (Measure.dirac (selectedWall S n) : Measure S10.Wall) E) =
      ∑' n, (fun W : {W : S10.Wall | Occurs S W} => if W.val ∈ E then (1 : ℝ≥0∞) else 0)
        (f n) := by
    apply tsum_congr
    rintro ⟨n, hn⟩
    obtain ⟨W, hW⟩ := Option.isSome_iff_exists.mp hn
    simp [Measure.dirac_apply' _ hE, selectedWall, f, hW, indicator_apply]
  refine h1.trans (((Equiv.ofBijective f hf).tsum_eq
    (fun W : {W : S10.Wall | Occurs S W} => if W.val ∈ E then (1 : ℝ≥0∞) else 0)).trans ?_)
  rw [tsum_subtype {W : S10.Wall | Occurs S W} (fun W => if W ∈ E then (1 : ℝ≥0∞) else 0)]
  apply tsum_congr
  intro W
  by_cases h : Occurs S W <;> simp [h]

theorem occurs_iff_singleton {S : WallSystem} (hS : DistinctLoops S) (W : S10.Wall) :
    P203.wallCounting S {W} ≠ 0 ↔ Occurs S W := by
  let := P206.wall_standardBorel
  rw [wallCounting_apply hS (measurableSet_singleton W)]
  simp [ENNReal.tsum_eq_zero]

/-- The two counting measures agree as soon as the same walls occur. -/
theorem localWallCounting_eq {S S' : WallSystem} (hS : DistinctLoops S)
    (hS' : DistinctLoops S') {O : Set ST3.Sphere} (hO : IsOpen O)
    (h : ∀ W, Occurs S' W ↔ Occurs S W ∧ W.loop.trace ⊆ O) :
    P203.localWallCounting O S = P203.wallCounting S' := by
  apply Measure.ext
  intro E hE
  rw [P203.localWallCounting, Measure.restrict_apply hE, wallCounting_apply hS'  hE,
    wallCounting_apply hS (hE.inter (P203.measurableSet_wallTrace_subset_open hO))]
  apply tsum_congr
  intro W
  have he : (Occurs S W ∧ W ∈ E ∩ {W : S10.Wall | W.loop.trace ⊆ O}) ↔
      (Occurs S' W ∧ W ∈ E) := by
    rw [h W]
    exact ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, h.1.2⟩⟩
  by_cases hW : Occurs S' W ∧ W ∈ E
  · rw [ite_eq_left hW, ite_eq_left (he.mpr hW)]
  · rw [ite_eq_right hW, ite_eq_right (fun h => hW (he.mp h))]

theorem occurs_of_localWallCounting {S S' : WallSystem} (hS : DistinctLoops S)
    (hS' : DistinctLoops S') {O : Set ST3.Sphere}
    (h : P203.localWallCounting O S = P203.wallCounting S') (W : S10.Wall) :
    Occurs S' W ↔ Occurs S W ∧ W.loop.trace ⊆ O := by
  let := P206.wall_standardBorel
  rw [← occurs_iff_singleton hS', ← h, P203.localWallCounting,
    Measure.restrict_apply (measurableSet_singleton W)]
  by_cases hW : W.loop.trace ⊆ O
  · rw [singleton_inter_of_mem (show W ∈ {W : S10.Wall | W.loop.trace ⊆ O} from hW),
      occurs_iff_singleton hS]
    simp [hW]
  · rw [singleton_inter_of_notMem (show W ∉ {W : S10.Wall | W.loop.trace ⊆ O} from hW)]
    simp [hW]

theorem slots_encard {S : WallSystem} (hS : DistinctLoops S) (L : ST3.Loop) :
    {n | ∃ W, S n = some W ∧ W.loop = L}.encard =
      if ∃ W, Occurs S W ∧ W.loop = L then 1 else 0 := by
  split_ifs with h
  · obtain ⟨W, ⟨n, hn⟩, hW⟩ := h
    have he : {j | ∃ V, S j = some V ∧ V.loop = L} = {n} := by
      ext j
      constructor
      · rintro ⟨V, hj, hV⟩
        exact hS j n V W hj hn (hV.trans hW.symm)
      · rintro rfl
        exact ⟨W, hn, hW⟩
    rw [he, encard_singleton]
  · rw [encard_eq_zero, eq_empty_iff_forall_notMem]
    rintro n ⟨W, hn, hW⟩
    exact h ⟨W, ⟨n, hn⟩, hW⟩

/-- Slot `(n, j)` survives when its wall is in no list before `n`. -/
def merge (x : LocalSamples) : WallSystem := fun k =>
  if ∃ m < k.unpair.1, ∃ i, (x m).2 i = (x k.unpair.1).2 k.unpair.2 then none
  else (x k.unpair.1).2 k.unpair.2

theorem measurable_merge : Measurable merge := by
  let := P206.wall_standardBorel
  have hs (n j : ℕ) : Measurable (fun x : LocalSamples => (x n).2 j) :=
    (measurable_pi_apply j).comp (measurable_pi_apply n).snd
  refine measurable_pi_iff.mpr fun k => Measurable.ite ?_ measurable_const (hs _ _)
  have he : {x : LocalSamples | ∃ m < k.unpair.1, ∃ i,
      (x m).2 i = (x k.unpair.1).2 k.unpair.2} =
      ⋃ m, ⋃ (_ : m < k.unpair.1), ⋃ i, {x : LocalSamples |
        (x m).2 i = (x k.unpair.1).2 k.unpair.2} := by
    ext x
    simp
  rw [he]
  exact MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun i =>
    measurableSet_eq_fun (hs m i) (hs _ _)

theorem merge_eq_some {x : LocalSamples} {k : ℕ} {W : S10.Wall} :
    merge x k = some W ↔ (x k.unpair.1).2 k.unpair.2 = some W ∧
      ∀ m < k.unpair.1, ¬ Occurs (x m).2 W := by
  unfold merge
  split_ifs with h
  · obtain ⟨m, hm, i, hi⟩ := h
    simp only [false_iff, not_and, not_forall, not_not]
    exact fun hW => ⟨m, hm, i, hi.trans hW⟩
  · refine ⟨fun hW => ⟨hW, ?_⟩, And.left⟩
    rintro m hm ⟨i, hi⟩
    exact h ⟨m, hm, i, hi.trans hW.symm⟩

theorem occurs_merge {x : LocalSamples} {W : S10.Wall} :
    Occurs (merge x) W ↔ ∃ n, Occurs (x n).2 W := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨_, _, (merge_eq_some.mp hk).1⟩
  · intro h
    obtain ⟨j, hj⟩ := Nat.find_spec h
    have hq : ∀ q : ℕ × ℕ, q = (Nat.find h, j) →
        (x q.1).2 q.2 = some W ∧ ∀ m < q.1, ¬ Occurs (x m).2 W := by
      rintro _ rfl
      exact ⟨hj, fun m hm => Nat.find_min h hm⟩
    exact ⟨Nat.pair (Nat.find h) j, merge_eq_some.mpr (hq _ (Nat.unpair_pair _ _))⟩

end CriticalFK.P1149
