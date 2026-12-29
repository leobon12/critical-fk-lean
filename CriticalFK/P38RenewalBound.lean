import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic

/-! A uniform occupation bound for a decreasing process. A fixed chance of
leaving a scale interval bounds the expected number of visits to that interval.
Summable bounds for large jumps then control the overshoot, independently of
the starting scale. No independence of the increments is required. -/

noncomputable section
set_option autoImplicit false
open Set MeasureTheory Function
open scoped ENNReal NNReal BigOperators

namespace CriticalFK.P38

theorem decreasing_exit_pairwise {Ω : Type*} {X : ℕ → Ω → ℝ}
    (hX : ∀ ω, Antitone (fun n => X n ω)) (a b : ℝ) :
    Pairwise (Disjoint on (fun n => {ω | a ≤ X n ω ∧ X n ω < b ∧ X (n + 1) ω < a})) := by
  intro m n hmn
  apply Set.disjoint_left.2
  intro ω hm hn
  rcases lt_or_gt_of_ne hmn with h | h
  · exact not_lt_of_ge hn.1 ((hX ω (Nat.succ_le_of_lt h)).trans_lt hm.2.2)
  · exact not_lt_of_ge hm.1 ((hX ω (Nat.succ_le_of_lt h)).trans_lt hn.2.2)

theorem scale_occupation_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {V E : ℕ → Set Ω}
    (hE : ∀ n, MeasurableSet (E n)) (hd : Pairwise (Disjoint on E))
    {p : ℝ≥0∞} (hp : p ≠ 0) (hpt : p ≠ ∞)
    (hexit : ∀ n, p * μ (V n) ≤ μ (E n)) :
    (∑' n, μ (V n)) ≤ p⁻¹ := by
  apply (ENNReal.mul_le_mul_iff_right hp hpt).1
  rw [ENNReal.mul_inv_cancel hp hpt, ← ENNReal.tsum_mul_left]
  calc
    (∑' n, p * μ (V n)) ≤ ∑' n, μ (E n) := ENNReal.tsum_le_tsum hexit
    _ = μ (⋃ n, E n) := (measure_iUnion hd hE).symm
    _ ≤ 1 := prob_le_one

theorem decreasing_scale_occupation_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hm : ∀ n, Measurable (X n)) (hX : ∀ ω, Antitone (fun n => X n ω))
    (a b : ℝ) {p : ℝ≥0∞} (hp : p ≠ 0) (hpt : p ≠ ∞)
    (hexit : ∀ n, p * μ {ω | a ≤ X n ω ∧ X n ω < b} ≤
      μ {ω | a ≤ X n ω ∧ X n ω < b ∧ X (n + 1) ω < a}) :
    (∑' n, μ {ω | a ≤ X n ω ∧ X n ω < b}) ≤ p⁻¹ := by
  apply scale_occupation_bound (fun n => ?_) (decreasing_exit_pairwise hX a b) hp hpt hexit
  exact (measurableSet_le measurable_const (hm n)).inter
    ((measurableSet_lt (hm n) measurable_const).inter
      (measurableSet_lt (hm (n + 1)) measurable_const))

theorem decreasing_exit_aepairwise {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : ∀ᵐ ω ∂μ, Antitone (fun n => X n ω)) (a b : ℝ) :
    Pairwise (AEDisjoint μ on
      (fun n => {ω | a ≤ X n ω ∧ X n ω < b ∧ X (n + 1) ω < a})) := by
  intro m n hmn
  apply measure_eq_zero_iff_ae_notMem.2
  filter_upwards [hX] with ω hω hh
  rcases lt_or_gt_of_ne hmn with h | h
  · exact not_lt_of_ge hh.2.1 ((hω (Nat.succ_le_of_lt h)).trans_lt hh.1.2.2)
  · exact not_lt_of_ge hh.1.1 ((hω (Nat.succ_le_of_lt h)).trans_lt hh.2.2.2)

theorem scale_occupation_ae_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {V E : ℕ → Set Ω}
    (hE : ∀ n, MeasurableSet (E n)) (hd : Pairwise (AEDisjoint μ on E))
    {p : ℝ≥0∞} (hp : p ≠ 0) (hpt : p ≠ ∞)
    (hexit : ∀ n, p * μ (V n) ≤ μ (E n)) :
    (∑' n, μ (V n)) ≤ p⁻¹ := by
  apply (ENNReal.mul_le_mul_iff_right hp hpt).1
  rw [ENNReal.mul_inv_cancel hp hpt, ← ENNReal.tsum_mul_left]
  calc
    (∑' n, p * μ (V n)) ≤ ∑' n, μ (E n) := ENNReal.tsum_le_tsum hexit
    _ = μ (⋃ n, E n) := (measure_iUnion₀ hd (fun n => (hE n).nullMeasurableSet)).symm
    _ ≤ 1 := prob_le_one

theorem decreasing_scale_occupation_ae_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hm : ∀ n, Measurable (X n))
    (hX : ∀ᵐ ω ∂μ, Antitone (fun n => X n ω))
    (a b : ℝ) {p : ℝ≥0∞} (hp : p ≠ 0) (hpt : p ≠ ∞)
    (hexit : ∀ n, p * μ {ω | a ≤ X n ω ∧ X n ω < b} ≤
      μ {ω | a ≤ X n ω ∧ X n ω < b ∧ X (n + 1) ω < a}) :
    (∑' n, μ {ω | a ≤ X n ω ∧ X n ω < b}) ≤ p⁻¹ := by
  apply scale_occupation_ae_bound (fun n => ?_)
    (decreasing_exit_aepairwise hX a b) hp hpt hexit
  exact (measurableSet_le measurable_const (hm n)).inter
    ((measurableSet_lt (hm n) measurable_const).inter
      (measurableSet_lt (hm (n + 1)) measurable_const))

theorem overshoot_union_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {V J : ℕ → ℕ → Set Ω} {B : Set Ω}
    {w : ℕ → ℝ≥0∞} {C : ℝ≥0∞}
    (hB : B ⊆ ⋃ j, ⋃ n, J j n)
    (hJ : ∀ j n, μ (J j n) ≤ w j * μ (V j n))
    (hV : ∀ j, (∑' n, μ (V j n)) ≤ C) :
    μ B ≤ (∑' j, w j) * C := by
  calc
    μ B ≤ μ (⋃ j, ⋃ n, J j n) := measure_mono hB
    _ ≤ ∑' j, μ (⋃ n, J j n) := measure_iUnion_le _
    _ ≤ ∑' j, ∑' n, μ (J j n) := ENNReal.tsum_le_tsum fun j => measure_iUnion_le _
    _ ≤ ∑' j, ∑' n, w j * μ (V j n) :=
      ENNReal.tsum_le_tsum fun j => ENNReal.tsum_le_tsum (hJ j)
    _ = ∑' j, w j * ∑' n, μ (V j n) := by
      congr 1
      funext j
      exact ENNReal.tsum_mul_left
    _ ≤ ∑' j, w j * C := ENNReal.tsum_le_tsum fun j =>
      mul_le_mul le_rfl (hV j) bot_le bot_le
    _ = _ := ENNReal.tsum_mul_right

/-- Each scale may have a different exit event. Their disjointness is needed
only within that scale; the bad jumps themselves need not be disjoint. -/
theorem overshoot_bound_of_exit_probability {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {V E J : ℕ → ℕ → Set Ω} {B : Set Ω}
    {p : ℝ≥0∞} (hp : p ≠ 0) (hpt : p ≠ ∞) {w : ℕ → ℝ≥0∞}
    (hE : ∀ j n, MeasurableSet (E j n))
    (hd : ∀ j, Pairwise (Disjoint on E j))
    (hexit : ∀ j n, p * μ (V j n) ≤ μ (E j n))
    (hB : B ⊆ ⋃ j, ⋃ n, J j n)
    (hJ : ∀ j n, μ (J j n) ≤ w j * μ (V j n)) :
    μ B ≤ (∑' j, w j) * p⁻¹ :=
  overshoot_union_bound hB hJ fun j =>
    scale_occupation_bound (hE j) (hd j) hp hpt (hexit j)

#print axioms decreasing_scale_occupation_bound
#print axioms overshoot_bound_of_exit_probability

end CriticalFK.P38
