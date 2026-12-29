import CriticalFK.P38WindowDiameter
import Mathlib.MeasureTheory.Measure.Continuity

/-! Countable measurable events for the largest cell at a given depth.
The diameter condition concerns every cell, including cells which contain
none of a prescribed finite set of marked points. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical ENNReal

namespace CriticalFK.P38

def LargeLevel (U : Window) (c : ℝ) (k : Fld U) (n : ℕ) (ε : ℝ) : Prop :=
  ∃ s : List ℕ, s.length = n ∧ ActiveNode U c k s ∧ ε ≤ planeNodeWeight U c k s

def MeshShrinks (U : Window) (c : ℝ) (k : Fld U) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ¬ LargeLevel U c k n ε

theorem measurableSet_largeLevel
    (hF : S10.TwoValuedFamilySpec S10.twoValuedFamily)
    (U : Window) (n : ℕ) (ε : ℝ) :
    MeasurableSet {p : ℝ × Fld U | LargeLevel U p.1 p.2 n ε} := by
  simp_rw [LargeLevel, ofPred_exists]
  apply MeasurableSet.iUnion
  intro s
  exact (MeasurableSet.const _).inter
    ((measurableSet_activeNode hF U s).inter
      (measurableSet_le measurable_const (measurable_planeNodeWeight hF U s)))

theorem largeLevel_of_le {U : Window} (hU : Bornology.IsBounded (points U))
    {c : ℝ} {k : Fld U} {ε : ℝ} {i j : ℕ} (hij : i ≤ j)
    (hj : LargeLevel U c k j ε) : LargeLevel U c k i ε := by
  obtain ⟨s, hs, hA, hw⟩ := hj
  refine ⟨s.drop (j - i), ?_, activeNode_drop hA _, hw.trans ?_⟩
  · rw [List.length_drop, hs]; omega
  · exact planeNodeWeight_drop hU c k s _

theorem largeLevel_antitone {U : Window} (hU : Bornology.IsBounded (points U))
    (c ε : ℝ) : Antitone (fun n => {k : Fld U | LargeLevel U c k n ε}) :=
  fun _ _ hij _ => largeLevel_of_le hU hij

theorem largeLevel_mono_threshold {U : Window} {c : ℝ} {k : Fld U}
    {n : ℕ} {ε δ : ℝ} (hδε : δ ≤ ε) (h : LargeLevel U c k n ε) :
    LargeLevel U c k n δ := by
  obtain ⟨s, hs, hA, hw⟩ := h
  exact ⟨s, hs, hA, hδε.trans hw⟩

theorem meshShrinks_iff_countable {U : Window}
    (hU : Bornology.IsBounded (points U)) (c : ℝ) (k : Fld U) :
    MeshShrinks U c k ↔ ∀ j : ℕ, ∃ n : ℕ,
      ¬ LargeLevel U c k n (1 / ((j : ℝ) + 1)) := by
  constructor
  · intro h j
    obtain ⟨n, hn⟩ := h _ Nat.one_div_pos_of_nat
    exact ⟨n, hn n le_rfl⟩
  · intro h ε hε
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := h j
    refine ⟨N, fun n hn hlarge => hN ?_⟩
    exact largeLevel_of_le hU hn (largeLevel_mono_threshold hj.le hlarge)

theorem measurableSet_meshShrinks
    (hF : S10.TwoValuedFamilySpec S10.twoValuedFamily)
    {U : Window} (hU : Bornology.IsBounded (points U)) :
    MeasurableSet {p : ℝ × Fld U | MeshShrinks U p.1 p.2} := by
  simp_rw [meshShrinks_iff_countable hU, ofPred_forall, ofPred_exists]
  exact MeasurableSet.iInter fun j : ℕ => MeasurableSet.iUnion fun n : ℕ =>
    (measurableSet_largeLevel hF U n (1 / ((j : ℝ) + 1))).compl

theorem meshShrinks_branchesShrink {U : Window} {c : ℝ} {k : Fld U}
    (h : MeshShrinks U c k) : BranchesShrink U c k := by
  intro f _
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  refine ⟨N, fun n hn => ?_⟩
  have hw : planeNodeWeight U c k (f n) < ε := by
    apply lt_of_not_ge
    intro hw
    exact hN n hn ⟨(f n).val, (f n).property.1, (f n).property.2, hw⟩
  simpa only [Real.dist_eq, sub_zero, planeNodeWeight,
    abs_of_nonneg Metric.diam_nonneg] using hw

theorem meshShrinks_of_finite_large {U : Window} {c : ℝ} {k : Fld U}
    (h : ∀ ε > 0, {s : List ℕ | ActiveNode U c k s ∧
      ε ≤ planeNodeWeight U c k s}.Finite) : MeshShrinks U c k := by
  intro ε hε
  obtain ⟨N, hN⟩ := ((h ε hε).image List.length).bddAbove
  refine ⟨N + 1, fun n hn hlarge => ?_⟩
  obtain ⟨s, hs, hA, hw⟩ := hlarge
  have hbound := hN (mem_image_of_mem List.length (show s ∈
    {s : List ℕ | ActiveNode U c k s ∧ ε ≤ planeNodeWeight U c k s} from ⟨hA, hw⟩))
  omega

theorem meshShrinks_iff_branchesShrink {U : Window}
    (hU : Bornology.IsBounded (points U)) {c : ℝ} {k : Fld U}
    (hf : ∀ n ε, 0 < ε → {s : List ℕ | s.length = n ∧ ActiveNode U c k s ∧
      ε ≤ planeNodeWeight U c k s}.Finite) :
    MeshShrinks U c k ↔ BranchesShrink U c k := by
  refine ⟨meshShrinks_branchesShrink, fun hb => meshShrinks_of_finite_large ?_⟩
  exact fun _ hε => finite_all_large_plane_of_branches hU hf hb hε

#print axioms measurableSet_meshShrinks
#print axioms meshShrinks_iff_branchesShrink

end CriticalFK.P38
