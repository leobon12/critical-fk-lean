import CriticalFK.P38CellMass
import CriticalFK.P201Limit
import Mathlib.Analysis.Normed.Group.Tannery

/-! A fixed ambient test can be used in every random cell. Smooth cutoffs
supported inside the cell recover both its mass and the sum of squared
masses of its children. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical

namespace CriticalFK.P38
open S10

theorem hasSum_cellMass_ambient {U : Window} (φ : Test U) (V : Window) (A : Layer) :
    HasSum (fun i => testMass φ (cell V A i))
      (∫ z in points V \ A.trace, φ z) := by
  rw [← iUnion_cell V A]
  exact hasSum_integral_iUnion (fun i => (cell V A i).isOpen.measurableSet)
    (fun _ _ h => cells_disjoint V A h) (P201.test_int φ).integrableOn

theorem testMass_cut_le {U V : Window} {χ : ℕ → ℂ → ℝ} (hc : P201.Cut V χ)
    {φ : Test U} (hφ : ∀ z, 0 ≤ φ z) (j : ℕ) (W : Window) :
    testMass (P201.nearV hc φ j) W ≤ testMass φ W := by
  apply integral_mono (P201.test_int _).integrableOn (P201.test_int φ).integrableOn
  intro z
  exact mul_le_of_le_one_left (hφ z) (hc.le_one j z)

theorem tendsto_testMass_cut {U V W : Window} {χ : ℕ → ℂ → ℝ}
    (hc : P201.Cut V χ) (hW : W ≤ V) (φ : Test U) :
    Tendsto (fun j => testMass (P201.nearV hc φ j) W) atTop (𝓝 (testMass φ W)) := by
  refine tendsto_integral_of_dominated_convergence (fun z => |φ z|)
    (fun j => (P201.nearV hc φ j).continuous.aestronglyMeasurable)
    (P201.test_int φ).abs.integrableOn
    (fun j => ae_of_all _ fun z => ?_) ?_
  · exact P201.abs_near_le hc φ j z
  · filter_upwards [ae_restrict_mem W.isOpen.measurableSet] with z hz
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hc.event z (hW hz)] with j hj
    show φ z = χ j z * φ z
    rw [hj, one_mul]

theorem tendsto_integral_cut {U V : Window} {χ : ℕ → ℂ → ℝ}
    (hc : P201.Cut V χ) (φ : Test U) :
    Tendsto (fun j => ∫ z, P201.nearV hc φ j z) atTop (𝓝 (testMass φ V)) := by
  convert tendsto_testMass_cut hc le_rfl φ using 1
  funext j
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun z hz => (P201.nearV hc φ j).zero_on_compl hz)).symm

theorem tendsto_cellSquareMass_cut {U V : Window} {χ : ℕ → ℂ → ℝ}
    (hc : P201.Cut V χ) {φ : Test U} (hφ : ∀ z, 0 ≤ φ z) (A : Layer) :
    Tendsto (fun j => ∑' i, testMass (P201.nearV hc φ j) (cell V A i) ^ 2) atTop
      (𝓝 (∑' i, testMass φ (cell V A i) ^ 2)) := by
  refine tendsto_tsum_of_dominated_convergence
    (summable_sq_of_nonneg (fun i => testMass_nonneg hφ (cell V A i))
      (hasSum_cellMass_ambient φ V A).summable)
    (fun i => (tendsto_testMass_cut hc (P202.cell_le' V A i) φ).pow 2)
    (Eventually.of_forall fun j i => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  apply pow_le_pow_left₀ _ (testMass_cut_le hc hφ j _) 2
  exact testMass_nonneg (fun z => mul_nonneg (hc.nonneg j z) (hφ z)) _

#print axioms tendsto_cellSquareMass_cut

end CriticalFK.P38
