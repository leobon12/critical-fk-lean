import CriticalFK.P38NodeBudget
import CriticalFK.P38AreaTest

/-! The fixed ambient cutoff converts the test-mass energy budget into
decay of the expected sum of squared cell areas. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal Classical

namespace CriticalFK.P38
open S10

def areaSquareFunction (V : Window) (_c : ℝ) (_k : Fld V) : ℝ≥0∞ :=
  volume (points V) ^ 2

theorem measurableLocal_areaSquareFunction : MeasurableLocalFunction areaSquareFunction := by
  intro W
  exact ((measurable_window_volume.comp measurable_fst).pow_const 2).ite
    (measurable_fst (Lib.N25_1.measurableSet_le_window W)) measurable_const

def expectedNodeAreaSquare (U : Window) (c : ℝ) (s : List ℕ) : ℝ≥0∞ :=
  ∫⁻ k, nodeFunction areaSquareFunction s U c k ∂gffLaw U (fun _ => c)

theorem node_mass_eq_area {B U : Window} (hU : Bornology.IsBounded (points U))
    {φ : Test B} (hφ : ∀ z ∈ points U, φ z = 1)
    (a c : ℝ) (k : Fld U) (s : List ℕ) :
    nodeFunction (windowMassFunction a φ) s U c k =
      ENNReal.ofReal (a ^ 2) * nodeFunction areaSquareFunction s U c k := by
  unfold nodeFunction
  by_cases hs : ActiveNode U c k s
  · simp only [ite_eq_left hs, windowMassFunction, areaSquareFunction]
    exact ofReal_testMass_sq_eq_area_sq hU hφ (node_domain_subset_root U c k s) a
  · simp only [ite_eq_right hs, mul_zero]

theorem expected_mass_eq_area (hF : TwoValuedFamilySpec twoValuedFamily)
    {B U : Window} (hU : Bornology.IsBounded (points U)) {φ : Test B}
    (hφ : ∀ z ∈ points U, φ z = 1) (c : ℝ) (s : List ℕ) :
    expectedNodeMass φ U c s =
      ENNReal.ofReal ((2 * heightGap) ^ 2) * expectedNodeAreaSquare U c s := by
  unfold expectedNodeMass expectedNodeAreaSquare
  simp_rw [node_mass_eq_area hU hφ]
  exact lintegral_const_mul _ (measurable_localFunction_at
    (measurable_nodeFunction hF measurableLocal_areaSquareFunction s) U c)

theorem expected_area_eq_mass (hF : TwoValuedFamilySpec twoValuedFamily)
    {B U : Window} (hU : Bornology.IsBounded (points U)) {φ : Test B}
    (hφ : ∀ z ∈ points U, φ z = 1) (c : ℝ) (s : List ℕ) :
    expectedNodeAreaSquare U c s =
      (ENNReal.ofReal ((2 * heightGap) ^ 2))⁻¹ * expectedNodeMass φ U c s := by
  rw [expected_mass_eq_area hF hU hφ]
  symm
  apply ENNReal.inv_mul_cancel_left _ ENNReal.ofReal_ne_top
  apply ne_of_gt
  rw [ENNReal.ofReal_pos]
  have : 0 < heightGap := by unfold heightGap; positivity
  positivity

theorem tendsto_expected_generation_area (hF : TwoValuedFamilySpec twoValuedFamily)
    {U : Window} (hU : P25.BoundedDisk U) (c : ℝ) :
    Tendsto (fun n => levelSum (expectedNodeAreaSquare U c) (n + 1)) atTop (𝓝 0) := by
  obtain ⟨B, φ, hB, hUB, hφ, hone⟩ := exists_area_test hU.2
  have hq : ENNReal.ofReal ((2 * heightGap) ^ 2) ≠ 0 := by
    apply ne_of_gt
    rw [ENNReal.ofReal_pos]
    have : 0 < heightGap := by unfold heightGap; positivity
    positivity
  have ht := ENNReal.Tendsto.const_mul
    (tendsto_expected_generation_mass hF hB hU hUB c hφ)
    (Or.inr (ENNReal.inv_ne_top.2 hq))
  simp only [mul_zero] at ht
  convert ht using 1
  funext n
  simp only [levelSum, expected_area_eq_mass hF hU.2 hone c, ENNReal.tsum_mul_left]

#print axioms tendsto_expected_generation_area

end CriticalFK.P38
