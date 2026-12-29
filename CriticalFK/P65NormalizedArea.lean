import CriticalFK.P65Affine
import CriticalFK.P65Disintegration

/-! The normalized area is a finite kernel, including at junk fields. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P65
open ST2

def total (γ : ℝ) (h : PlaneField) : ℝ≥0∞ := MoT.planeArea γ h univ

theorem measurable_total (γ : ℝ) : Measurable (total γ) :=
  (Measure.measurable_coe MeasurableSet.univ).comp (MoT.S04C3.meas_plane γ)

def normalizedArea (γ : ℝ) : Kernel PlaneField Sphere where
  toFun h := (total γ h)⁻¹ • originalArea γ h
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro B hB
    exact (measurable_total γ).inv.mul
      ((Measure.measurable_coe hB).comp (measurable_originalArea γ))

theorem originalArea_univ (γ : ℝ) (h : PlaneField) :
    originalArea γ h univ = total γ h := by
  exact Measure.map_apply_of_aemeasurable P11.measurable_pt.aemeasurable MeasurableSet.univ

instance normalizedArea_finite (γ : ℝ) : IsFiniteKernel (normalizedArea γ) := by
  refine ⟨1, ENNReal.one_lt_top, fun h => ?_⟩
  change (total γ h)⁻¹ * originalArea γ h univ ≤ 1
  rw [originalArea_univ]
  exact ENNReal.inv_mul_le_one _

theorem normalizedArea_probability {γ : ℝ} {h : PlaneField}
    (h0 : total γ h ≠ 0) (ht : total γ h ≠ ⊤) :
    IsProbabilityMeasure (normalizedArea γ h) := by
  constructor
  change (total γ h)⁻¹ * originalArea γ h univ = 1
  rw [originalArea_univ, ENNReal.inv_mul_cancel h0 ht]

theorem normalizedArea_no_atoms {γ : ℝ} {h : PlaneField}
    (hh : ∀ z, originalArea γ h {z} = 0) :
    ∀ z, normalizedArea γ h {z} = 0 := by
  intro z
  change (total γ h)⁻¹ * originalArea γ h {z} = 0
  rw [hh, mul_zero]

theorem normalizedArea_affine {γ : ℝ} {h : PlaneField} (hh : MoT.Anc.AreaRule γ ⊤ h)
    (a b : ℂ) (ha : a ≠ 0) :
    normalizedArea γ (MoT.chg γ ⊤ (MoT.Sk03.simil a b) h) =
      (normalizedArea γ h).map (affineMap a b ha).symm := by
  change (total γ (MoT.chg γ ⊤ (MoT.Sk03.simil a b) h))⁻¹ •
    originalArea γ (MoT.chg γ ⊤ (MoT.Sk03.simil a b) h) =
      ((total γ h)⁻¹ • originalArea γ h).map (affineMap a b ha).symm
  rw [Measure.map_smul _ (affineMap a b ha).symm.continuous.measurable.aemeasurable]
  rw [originalArea_affine hh a b ha]
  congr 1
  exact congrArg Inv.inv (area_total_affine hh a b ha)

theorem normalizedArea_shift (γ : ℝ) (h : PlaneField) (c : ℝ) :
    normalizedArea γ (shift h c) = normalizedArea γ h := by
  have hk0 : ENNReal.ofReal (Real.exp (γ * c)) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have hkt : ENNReal.ofReal (Real.exp (γ * c)) ≠ ⊤ := ENNReal.ofReal_ne_top
  change (MoT.planeArea γ (shift h c) univ)⁻¹ •
      (MoT.planeArea γ (shift h c)).map pt = _
  rw [P11.planeArea_shift, Measure.map_smul _ P11.measurable_pt.aemeasurable,
    Measure.smul_apply, smul_eq_mul, smul_smul,
    ENNReal.mul_inv (Or.inl hk0) (Or.inl hkt), mul_right_comm,
    ENNReal.inv_mul_cancel hk0 hkt, one_mul]
  rfl

theorem normalizedArea_at_one {γ : ℝ} {h : PlaneField}
    (hh : originalArea γ h univ = 1) : normalizedArea γ h = originalArea γ h := by
  change (total γ h)⁻¹ • originalArea γ h = _
  rw [← originalArea_univ, hh, inv_one, one_smul]

theorem normalizedArea_areaNormalize (γ : ℝ) (h : PlaneField) :
    normalizedArea γ (areaNormalize γ h) = normalizedArea γ h :=
  normalizedArea_shift γ h _

end CriticalFK.P65
