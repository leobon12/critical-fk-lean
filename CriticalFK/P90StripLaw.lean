import CriticalFK.P90Strip

/-! P90, U4.1-strip-law: the perimeter tilt, the constant shift and the Borel kernel. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.Anc6
open scoped ENNReal NNReal
namespace CriticalFK.P90

open CriticalFK.S04

instance : IsProbabilityMeasure stripNoiseLaw := by unfold stripNoiseLaw; infer_instance

theorem measurable_power (γ : ℝ) : Measurable (perimeterPower γ) :=
  (measurable_perimeter γ).pow_const _

/-- The power of the perimeter on the half-plane, as a function of the field. -/
def rawPower (γ : ℝ) (h : HField) : ℝ≥0∞ := ENNReal.ofReal (perimeter γ h) ^ exponent γ

theorem measurable_rawPower (γ : ℝ) : Measurable (rawPower γ) :=
  (S04C3.meas_perimeter γ).ennreal_ofReal.pow_const _

def unitFactor (γ : ℝ) : ℝ≥0∞ := (ENNReal.ofReal (gap γ) ^ exponent γ)⁻¹

theorem unitFactor_ne {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) : unitFactor γ ≠ 0 ∧ unitFactor γ ≠ ⊤ :=
  ⟨ENNReal.inv_ne_zero.2 (ENNReal.rpow_lt_top_of_nonneg (exponent_pos hγ).le ENNReal.ofReal_ne_top).ne,
    ENNReal.inv_ne_top.2 (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 (gap_pos hγ)) ENNReal.ofReal_ne_top).ne'⟩

theorem power_bead {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) :
    perimeterPower γ =ᵐ[stripNoiseLaw] fun ω => unitFactor γ * rawPower γ (bead γ ω) := by
  filter_upwards [perimeter_bead hγ] with ω h
  rw [perimeterPower, h.2, ENNReal.ofReal_div_of_pos (gap_pos hγ),
    ENNReal.div_rpow_of_nonneg _ _ (exponent_pos hγ).le, div_eq_mul_inv, mul_comm]
  rfl

theorem raw_moment {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) :
    0 < ∫⁻ h, rawPower γ h ∂maxZero γ (wedgeDrift γ 2) ∧
      ∫⁻ h, rawPower γ h ∂maxZero γ (wedgeDrift γ 2) < ⊤ :=
  GEN.perimeter_moment hγ (by rw [wedge_drift hγ]; exact drift_pos hγ) (exponent_pos hγ) (exponent_lt hγ)

theorem moment_eq {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) :
    perimeterMoment γ = unitFactor γ * ∫⁻ h, rawPower γ h ∂maxZero γ (wedgeDrift γ 2) := by
  rw [perimeterMoment, lintegral_congr_ae (power_bead hγ), ← map_bead,
    lintegral_map' (measurable_rawPower γ).aemeasurable (aem_bead γ)]
  exact lintegral_const_mul'' _ ((measurable_rawPower γ).comp_aemeasurable (aem_bead γ))

theorem moment_pos {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) : 0 < perimeterMoment γ ∧ perimeterMoment γ < ⊤ := by
  rw [moment_eq hγ]
  exact ⟨ENNReal.mul_pos (unitFactor_ne hγ).1 (raw_moment hγ).1.ne',
    ENNReal.mul_lt_top (unitFactor_ne hγ).2.lt_top (raw_moment hγ).2⟩

theorem tilt_probability {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) : IsProbabilityMeasure (diskTilt γ) := by
  constructor
  rw [diskTilt, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  simp only [div_eq_mul_inv]
  rw [lintegral_mul_const _ (measurable_power γ)]
  exact ENNReal.mul_inv_cancel (moment_pos hγ).1.ne' (moment_pos hγ).2.ne

theorem tilt_ac (γ : ℝ) : diskTilt γ ≪ stripNoiseLaw := withDensity_absolutelyContinuous _ _

/-- The tilted law of the maximum-zero field on the half-plane. -/
def tiltedBead (γ : ℝ) : Measure HField :=
  IGBlueprint.normalize (weight (maxZero γ (wedgeDrift γ 2)) fun h => perimeter γ h ^ (2 * wedgeDrift γ 2 / γ))

theorem tilt_density {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) :
    (fun ω => perimeterPower γ ω / perimeterMoment γ) =ᵐ[stripNoiseLaw]
      fun ω => rawPower γ (bead γ ω) / ∫⁻ h, rawPower γ h ∂maxZero γ (wedgeDrift γ 2) := by
  filter_upwards [power_bead hγ] with ω h
  rw [h, moment_eq hγ, ENNReal.mul_div_mul_left _ _ (unitFactor_ne hγ).1 (unitFactor_ne hγ).2]

theorem tilt_map {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) : (diskTilt γ).map (bead γ) = tiltedBead γ := by
  rw [diskTilt, withDensity_congr_ae (tilt_density hγ),
    F12.map_density _ (aem_bead γ) ((measurable_rawPower γ).div_const _), map_bead,
    F12.density_div_integral _ (measurable_rawPower γ), tiltedBead,
    S04C3.mass_weight (S04C3.perim_pos hγ (by rw [wedge_drift hγ]; exact drift_pos hγ))]
  simp only [wedge_drift hγ]
  rfl

/-! ## The kernel -/

theorem measurable_joint (γ : ℝ) :
    Measurable fun p : ℝ × StripNoise => initialDiskField γ p.1 p.2 := by
  refine S04C3.meas_shift ((measurable_stripShape γ).comp measurable_snd) ?_
  exact ((measurable_fst.div ((measurable_perimeter γ).comp measurable_snd).ennreal_toReal).log).const_mul _

theorem measurable_field (γ ℓ : ℝ) : Measurable (initialDiskField γ ℓ) :=
  S04C3.meas_shift (measurable_stripShape γ)
    (((measurable_const.div (measurable_perimeter γ).ennreal_toReal).log).const_mul (2 / γ))

theorem measurable_law {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) : Measurable (initialDiskLaw γ) := by
  have := tilt_probability hγ
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have e : (fun ℓ => initialDiskLaw γ ℓ s) = fun ℓ => diskTilt γ
      (Prod.mk ℓ ⁻¹' ((fun p : ℝ × StripNoise => initialDiskField γ p.1 p.2) ⁻¹' s)) := by
    funext ℓ
    rw [initialDiskLaw, Measure.map_apply (measurable_field γ ℓ) hs]
    rfl
  rw [e]
  exact measurable_measure_prodMk_left (measurable_joint γ hs)

/-! ## The ordinary disk -/

theorem field_bead {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) {ℓ : ℝ} : ∀ᵐ ω ∂stripNoiseLaw,
    toStrip γ (IGBlueprint.shift (bead γ ω) ((γ / 2)⁻¹ * Real.log (gap γ * ℓ / perimeter γ (bead γ ω)))) =
      initialDiskField γ ℓ ω := by
  filter_upwards [strip_bead hγ, perimeter_bead hγ] with ω h1 h2
  have hg := gap_pos hγ
  have hp := h2.1
  rw [toStrip, S08J.chg_shift S06O2.conf_exp]
  rw [show chg γ quantumStrip Complex.exp (bead γ ω) = stripShape γ ω from h1, initialDiskField, perimeterShift,
    h2.2, ENNReal.toReal_ofReal (div_pos hp hg).le]
  congr 1
  rw [inv_div]
  congr 2
  field_simp

theorem disk_eq {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) (ℓ : ℝ) :
    initialDiskLaw γ ℓ = ordinaryDiskStrip γ (gap γ * ℓ) := by
  have hs : Measurable fun h : HField =>
      IGBlueprint.shift h ((γ / 2)⁻¹ * Real.log (gap γ * ℓ / perimeter γ h)) :=
    S04C3.meas_shift measurable_id ((measurable_const.div (S04C3.meas_perimeter γ)).log.const_mul _)
  have ht : Measurable (toStrip γ) := measurable_chg γ S06O2.conf_exp
  have hb : AEMeasurable (bead γ) (diskTilt γ) := (aem_bead γ).mono_ac (tilt_ac γ)
  have e : ordinaryDiskStrip γ (gap γ * ℓ) = ((tiltedBead γ).map fun h : HField =>
      IGBlueprint.shift h ((γ / 2)⁻¹ * Real.log (gap γ * ℓ / perimeter γ h))).map (toStrip γ) := rfl
  rw [e, Measure.map_map ht hs, ← tilt_map hγ,
    AEMeasurable.map_map_of_aemeasurable (ht.comp hs).aemeasurable hb]
  exact Measure.map_congr ((tilt_ac γ).ae_le ((field_bead hγ).mono fun ω h => h.symm))

theorem law_total {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∀ᵐ h ∂initialDiskLaw γ ℓ, stripBoundaryBelow γ h univ = ENNReal.ofReal ℓ := by
  have hg := gap_pos hγ
  have hl : 0 < gap γ * ℓ := mul_pos hg hℓ
  have h := (GEN.diskAt_spec hγ (weight_lower hγ) (by nlinarith [hγ.1]) hl).2
  rw [disk_eq hγ ℓ]
  refine (ae_map_iff (measurable_chg γ S06O2.conf_exp).aemeasurable
    (measurableSet_eq_fun (measurable_total γ) measurable_const)).2 ?_
  refine h.mono fun h hh => ?_
  refine (total_perimeter hγ (hh.symm ▸ hl)).trans ?_
  rw [hh, mul_div_cancel_left₀ _ hg.ne']

/-- **U4.1-strip-law**, with no hypotheses. -/
theorem U4_1_strip_law_of : CriticalFK.S04.U4_1_strip_law := by
  intro γ h
  have hγ := sub_mem h
  have hP := tilt_probability hγ
  refine ⟨measurable_stripShape γ, measurable_perimeter γ, ?_, moment_pos hγ, hP,
    (measurable_law hγ).comp measurable_subtype_coe, fun ℓ hℓ => ⟨measurable_field γ ℓ, ?_, disk_eq hγ ℓ, law_total hγ hℓ⟩⟩
  · filter_upwards [perimeter_bead hγ] with ω hω
    rw [hω.2]
    exact ⟨ENNReal.ofReal_pos.2 (div_pos hω.1 (gap_pos hγ)), ENNReal.ofReal_lt_top⟩
  · exact (Measure.isProbabilityMeasure_map_iff (measurable_field γ ℓ).aemeasurable).2 hP

end CriticalFK.P90
