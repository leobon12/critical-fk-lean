import CriticalFK.F12Definitions
import MoT.GEN

noncomputable section
open MeasureTheory Set IGBlueprint MoT MoT.Anc
open scoped ENNReal

namespace CriticalFK.F12

theorem areaDivisor_pos {γ : ℝ} (hγ : γ < 2) : 0 < areaDivisor γ := by
  unfold areaDivisor
  positivity

theorem radialDrift_eq {γ : ℝ} (hγ : γ ≠ 0) :
    radialDrift γ = coneDrift γ (4 - γ ^ 2) := by
  unfold radialDrift coneDrift
  field_simp
  ring

theorem ordinary_weight_range {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
    4 - γ ^ 2 ∈ Ioo (0 : ℝ) 4 := by
  constructor <;> nlinarith [hγ.1, hγ.2]

theorem radialDrift_pos {γ : ℝ} (hγ : γ ∈ Ioo 0 2) : 0 < radialDrift γ := by
  rw [radialDrift_eq hγ.1.ne', coneDrift]
  exact div_pos (ordinary_weight_range hγ).1 (by linarith [hγ.1])

theorem tiltExponent_pos {γ : ℝ} (hγ : γ ∈ Ioo 0 2) : 0 < tiltExponent γ := by
  exact div_pos (mul_pos (by norm_num) (radialDrift_pos hγ)) hγ.1

theorem tiltExponent_lt {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
    tiltExponent γ < 4 / γ ^ 2 := by
  have he : tiltExponent γ = 4 / γ ^ 2 - 1 := by
    unfold tiltExponent radialDrift
    field_simp [hγ.1.ne']
    ring
  rw [he]
  linarith

instance (γ : ℝ) : IsProbabilityMeasure (maximumZeroLaw γ) :=
  inferInstanceAs (IsProbabilityMeasure (Anc.maxZeroC γ (radialDrift γ)))

theorem maximum_zero_representation (γ : ℝ) :
    maximumZeroLaw γ = (fieldSample ⊤ latC).map
      (fun p => radField γ (hat 1 (radialDrift γ) p.1) p.2) := by
  simp only [maximumZeroLaw, maxZeroC, beadOf, zero_add]

theorem measurable_normalizedSphereMass (γ : ℝ) :
    Measurable (normalizedSphereMass γ) :=
  (S04C3.meas_sphere γ).div_const _

theorem measurable_centeredRepresentative (γ : ℝ) :
    Measurable (centeredRepresentative γ) :=
  S04C3.meas_shift measurable_id
    (((measurable_normalizedSphereMass γ).log.const_mul _).neg)

theorem normalizedSphereMass_pos {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
    ∀ᵐ h ∂maximumZeroLaw γ, 0 < normalizedSphereMass γ h := by
  filter_upwards [S04C3.sphere_pos hγ (radialDrift_pos hγ)] with h hh
  exact div_pos hh (areaDivisor_pos hγ.2)

theorem raw_tilt_moment {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
    (0 < ∫⁻ h, ENNReal.ofReal (sphereArea γ h) ^ tiltExponent γ
      ∂maximumZeroLaw γ) ∧
    (∫⁻ h, ENNReal.ofReal (sphereArea γ h) ^ tiltExponent γ
      ∂maximumZeroLaw γ) < ⊤ := by
  unfold maximumZeroLaw
  rw [radialDrift_eq hγ.1.ne']
  exact GEN.sphere_moment hγ (ordinary_weight_range hγ).1
    (tiltExponent_pos hγ) (tiltExponent_lt hγ)

/-- Multiplying a finite nonzero measure by a finite nonzero constant
does not change its normalized probability law. -/
theorem normalize_smul {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    {c : ℝ≥0∞} (hc : c ≠ 0) (hc' : c ≠ ⊤) :
    IGBlueprint.normalize (c • μ) = IGBlueprint.normalize μ := by
  unfold IGBlueprint.normalize
  rw [Measure.smul_apply, smul_eq_mul, smul_smul,
    ENNReal.mul_inv (Or.inl hc) (Or.inl hc')]
  congr 1
  rw [mul_assoc, mul_comm (μ univ)⁻¹ c, ← mul_assoc,
    ENNReal.inv_mul_cancel hc hc', one_mul]

/-- An explicit density divided by its integral is the normalized weighted law. -/
theorem withDensity_const_mul_explicit {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) {f : Ω → ℝ≥0∞} (hf : Measurable f) (c : ℝ≥0∞) :
    (μ.withDensity fun x => c * f x) = c • μ.withDensity f := by
  ext s hs
  rw [withDensity_apply _ hs, Measure.smul_apply, smul_eq_mul,
    withDensity_apply _ hs]
  exact lintegral_const_mul c hf

theorem density_div_integral {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) {f : Ω → ℝ≥0∞} (hf : Measurable f) :
    (μ.withDensity fun x => f x / ∫⁻ y, f y ∂μ) =
      IGBlueprint.normalize (μ.withDensity f) := by
  simp only [div_eq_mul_inv]
  have he : (fun x => f x * (∫⁻ y, f y ∂μ)⁻¹) =
      (fun x => (∫⁻ y, f y ∂μ)⁻¹ * f x) := by
    funext x
    simp [mul_comm]
  rw [he, withDensity_const_mul_explicit μ hf, IGBlueprint.normalize,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]

theorem tiltMoment_pos {γ : ℝ} (hγ : γ ∈ Ioo 0 2) : 0 < tiltMoment γ :=
  S04C3.mass_pos (measurable_normalizedSphereMass γ) (normalizedSphereMass_pos hγ) _

theorem normalized_tilt_factor {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (h : PlaneField) :
    ENNReal.ofReal (normalizedSphereMass γ h) ^ tiltExponent γ =
      (ENNReal.ofReal (areaDivisor γ) ^ tiltExponent γ)⁻¹ *
        ENNReal.ofReal (sphereArea γ h) ^ tiltExponent γ := by
  rw [normalizedSphereMass, ENNReal.ofReal_div_of_pos (areaDivisor_pos hγ.2),
    ENNReal.div_rpow_of_nonneg _ _ (tiltExponent_pos hγ).le, div_eq_mul_inv,
    mul_comm]

theorem tiltMoment_lt_top {γ : ℝ} (hγ : γ ∈ Ioo 0 2) : tiltMoment γ < ⊤ := by
  unfold tiltMoment
  simp_rw [normalized_tilt_factor hγ]
  rw [lintegral_const_mul _ ((S04C3.meas_sphere γ).ennreal_ofReal.pow_const _)]
  exact ENNReal.mul_lt_top
    (ENNReal.inv_lt_top.2 (ENNReal.rpow_pos
      (ENNReal.ofReal_pos.2 (areaDivisor_pos hγ.2)) ENNReal.ofReal_ne_top))
    (raw_tilt_moment hγ).2

theorem tiltedShapeLaw_eq_normalize {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
    tiltedShapeLaw γ = IGBlueprint.normalize
      (weight (maximumZeroLaw γ) fun h => sphereArea γ h ^ tiltExponent γ) := by
  unfold tiltedShapeLaw tiltMoment
  rw [density_div_integral ((maximumZeroLaw γ))
    ((measurable_normalizedSphereMass γ).ennreal_ofReal.pow_const _)]
  simp_rw [normalized_tilt_factor hγ]
  have hd : ((maximumZeroLaw γ).withDensity fun h =>
      (ENNReal.ofReal (areaDivisor γ) ^ tiltExponent γ)⁻¹ *
        ENNReal.ofReal (sphereArea γ h) ^ tiltExponent γ) =
      (ENNReal.ofReal (areaDivisor γ) ^ tiltExponent γ)⁻¹ •
        (maximumZeroLaw γ).withDensity
          (fun h => ENNReal.ofReal (sphereArea γ h) ^ tiltExponent γ) := by
    exact withDensity_const_mul_explicit (maximumZeroLaw γ)
      ((S04C3.meas_sphere γ).ennreal_ofReal.pow_const (tiltExponent γ)) _
  rw [hd]
  rw [normalize_smul _ (ENNReal.inv_ne_zero.2
    (ENNReal.rpow_lt_top_of_nonneg (tiltExponent_pos hγ).le ENNReal.ofReal_ne_top).ne)
    (ENNReal.inv_ne_top.2 (ENNReal.rpow_pos
      (ENNReal.ofReal_pos.2 (areaDivisor_pos hγ.2)) ENNReal.ofReal_ne_top).ne')]
  rw [S04C3.mass_weight (P₀ := maximumZeroLaw γ)
    (S04C3.sphere_pos hγ (radialDrift_pos hγ)) (tiltExponent γ)]

theorem tiltedShapeLaw_probability {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
    IsProbabilityMeasure (tiltedShapeLaw γ) := by
  rw [tiltedShapeLaw_eq_normalize hγ]
  exact S04C3.prob_norm (S04C3.meas_sphere γ)
    (S04C3.sphere_pos hγ (radialDrift_pos hγ)) (raw_tilt_moment hγ).2

theorem tiltedShapeLaw_ac (γ : ℝ) : tiltedShapeLaw γ ≪ maximumZeroLaw γ :=
  withDensity_absolutelyContinuous _ _

end CriticalFK.F12
