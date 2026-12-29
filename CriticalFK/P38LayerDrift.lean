import CriticalFK.P38LayerEnergy
import CriticalFK.P38CellMass
import CriticalFK.P38GreenSum
import CriticalFK.P38HeightCoupling

/-! A one-layer energy decrease. The estimate uses only the two-valued
local-set prescription; it does not require independent component signs. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal Classical

namespace CriticalFK.P38
open S10

def cellSquareMass {U : Window} (φ : Test U) (V : Window) (A : Layer) : ℝ :=
  ∑' i, testMass φ (cell V A i) ^ 2

theorem cellSquareMass_nonneg {U : Window} (φ : Test U) (V : Window) (A : Layer) :
    0 ≤ cellSquareMass φ V A := tsum_nonneg fun _ => sq_nonneg _

theorem measurable_cellSquareMass {U : Window} (φ : Test U) :
    Measurable fun p : Window × Layer => cellSquareMass φ p.1 p.2 := by
  exact Measurable.tsum fun i => ((measurable_testMass φ).comp
    (P202.measurable_cell i)).pow_const 2

def layerCost {U : Window} (a : ℝ) (φ : Test U) (A : Layer) : ℝ :=
  P201.gv (points U \ A.trace) φ + 2 * a ^ 2 * cellSquareMass φ U A

theorem measurable_layerCost {U : Window} (hU : Bornology.IsBounded (points U))
    (a : ℝ) (φ : Test U) : Measurable (layerCost a φ) := by
  have hg : Measurable fun A : Layer => P201.gv (points U \ A.trace) φ := by
    have hm := (P201.meas_gv hU φ).comp
      (P201.meas_off.comp (measurable_const.prodMk measurable_id :
        Measurable fun A : Layer => (U, A)))
    convert hm using 1
    funext A
    dsimp only [Function.comp_apply]
    rw [inf_eq_left.2 (P201.off_le U A)]
    rfl
  exact hg.add (((measurable_cellSquareMass φ).comp
    (measurable_const.prodMk measurable_id)).const_mul _)

theorem layerCost_nonneg {U : Window} (hU : Bornology.IsBounded (points U))
    (a : ℝ) (φ : Test U) (A : Layer) : 0 ≤ layerCost a φ A := by
  have hg := P201.gv_nonneg hU (P201.off_le U A) φ
  exact add_nonneg hg (mul_nonneg (by positivity) (cellSquareMass_nonneg φ U A))

theorem zero_layer_drift {U : Window} (hU : Bornology.IsBounded (points U))
    {a : ℝ} (ha : 0 < a) {P : Measure (Fld U × Layer)}
    (hP : TwoValuedCoupling U 0 a a P) {φ : Test U} (hφ : ∀ z, 0 ≤ φ z) :
    ∫⁻ x, ENNReal.ofReal (layerCost a φ x.2) ∂P ≤
      ENNReal.ofReal (P201.gv (points U) φ + a ^ 2 * (∫ z, φ z) ^ 2) := by
  have : IsProbabilityMeasure P := hP.1
  have hb : ∀ᵐ x ∂P, layerCost a φ x.2 ≤
      P201.gv (points U \ x.2.trace) φ + (∫ z, layerMean U x.2 z * φ z) ^ 2 +
        a ^ 2 * (∫ z, φ z) ^ 2 := by
    filter_upwards [hP.2.2.1] with x hx
    have hl : ∀ n, CellIndex U x.2 n → x.2.label n = -a ∨ x.2.label n = a := by
      simpa only [zero_sub, zero_add] using hx.2.2.2
    change P201.gv (points U \ x.2.trace) φ +
      2 * a ^ 2 * cellSquareMass φ U x.2 ≤ _
    have hb := layer_mass_bound ha hl hx.2.1 hφ
    change 2 * a ^ 2 * cellSquareMass φ U x.2 ≤ _ at hb
    linarith
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal
        (P201.gv (points U \ x.2.trace) φ + (∫ z, layerMean U x.2 z * φ z) ^ 2 +
          a ^ 2 * (∫ z, φ z) ^ 2) ∂P :=
      lintegral_mono_ae (hb.mono fun _ hx => ENNReal.ofReal_le_ofReal hx)
    _ = (∫⁻ x, ENNReal.ofReal (P201.gv (points U \ x.2.trace) φ +
        (∫ z, layerMean U x.2 z * φ z) ^ 2) ∂P) +
        ENNReal.ofReal (a ^ 2 * (∫ z, φ z) ^ 2) := by
      have he (x : Fld U × Layer) :
          ENNReal.ofReal (P201.gv (points U \ x.2.trace) φ +
            (∫ z, layerMean U x.2 z * φ z) ^ 2 + a ^ 2 * (∫ z, φ z) ^ 2) =
          ENNReal.ofReal (P201.gv (points U \ x.2.trace) φ +
            (∫ z, layerMean U x.2 z * φ z) ^ 2) +
          ENNReal.ofReal (a ^ 2 * (∫ z, φ z) ^ 2) := by
        apply ENNReal.ofReal_add _ (by positivity)
        have hg := P201.gv_nonneg hU (P201.off_le U x.2) φ
        exact add_nonneg hg (sq_nonneg _)
      simp_rw [he]
      rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
    _ = _ := by
      rw [layer_energy_identity hU hP, zero_mul, zero_pow (by decide : 2 ≠ 0), add_zero]
      exact (ENNReal.ofReal_add (P201.gv_nonneg hU le_rfl φ) (by positivity)).symm

theorem layerCost_heightShift {U : Window} (a d : ℝ) (φ : Test U) (A : Layer) :
    layerCost a φ (layerHeightShift d A) = layerCost a φ A := rfl

theorem layer_drift {U : Window} (hU : Bornology.IsBounded (points U))
    {c a : ℝ} (ha : 0 < a) {P : Measure (Fld U × Layer)}
    (hP : TwoValuedCoupling U c a a P) {φ : Test U} (hφ : ∀ z, 0 ≤ φ z) :
    ∫⁻ x, ENNReal.ofReal (layerCost a φ x.2) ∂P ≤
      ENNReal.ofReal (P201.gv (points U) φ + a ^ 2 * (∫ z, φ z) ^ 2) := by
  have hQ := twoValuedCoupling_heightShift (P201.adm hU) hP (-c)
  rw [add_neg_cancel] at hQ
  have hb := zero_layer_drift hU ha hQ hφ
  calc
    _ = ∫⁻ x, ENNReal.ofReal (layerCost a φ x.2)
        ∂P.map (couplingHeightEquiv U (-c)) :=
      (lintegral_map ((measurable_layerCost hU a φ).comp measurable_snd).ennreal_ofReal
        (couplingHeightEquiv U (-c)).measurable).symm
    _ ≤ _ := hb

theorem layerCost_eq_child_energy {U : Window} (hU : Bornology.IsBounded (points U))
    (a : ℝ) {φ : Test U} (hφ : ∀ z, 0 ≤ φ z) (A : Layer) :
    layerCost a φ A =
      (∑' i, (P201.gv (points (cell U A i)) φ + a ^ 2 * testMass φ (cell U A i) ^ 2)) +
        a ^ 2 * cellSquareMass φ U A := by
  have hg := green_hasSum hU (fun i => cell_subset U A i)
    (fun _ _ h => cells_disjoint U A h) φ
  rw [iUnion_cell] at hg
  have hm := summable_sq_of_nonneg (fun i => testMass_nonneg hφ (cell U A i))
    (hasSum_cellMass φ A).summable
  rw [hg.summable.tsum_add (hm.mul_left _), tsum_mul_left, hg.tsum_eq]
  unfold layerCost cellSquareMass
  ring

#print axioms layer_drift
#print axioms layerCost_eq_child_energy

end CriticalFK.P38
