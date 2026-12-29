import CriticalFK.F12Tilt

/-! # Lemma 2.3: disintegration of the ordinary MoT sphere at its maximum -/

noncomputable section
open MeasureTheory Set IGBlueprint MoT MoT.Anc
open scoped ENNReal

namespace CriticalFK.F12

/-- The pushforward used for the maximum-zero field is a measurable
random-field construction, rather than the value of `map` on a bad map. -/
theorem maximum_zero_aemeasurable (γ : ℝ) :
    AEMeasurable
      (fun p : TwoSided × PlaneField => radField γ (hat 1 (radialDrift γ) p.1) p.2)
      (fieldSample ⊤ latC) := by
  simpa only [beadOf, zero_add] using
    (S04C3.aem_zero (U := ⊤) latC γ zero_le_one (radialDrift γ))

/-- The radial part has maximum zero at time zero on a conull event. -/
theorem radial_maximum_at_zero (γ : ℝ) :
    ∀ᵐ p ∂fieldSample ⊤ latC,
      hat 1 (radialDrift γ) p.1 0 = 0 ∧
      ∀ t : ℝ, hat 1 (radialDrift γ) p.1 t ≤ 0 := by
  filter_upwards [SRO3.ae_good_sample (U := ⊤) latC] with p hp
  refine ⟨?_, fun t => hat_nonpos _ _ _ _⟩
  have hz : ∀ i, p.1.2.2 i 0 = 0 := fun i => (hp.2.2 i).1
  simp [hat, condPos, hz]

theorem sphereAt_eq_tilted {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (A : ℝ) :
    sphereAt γ (4 - γ ^ 2) A = (tiltedShapeLaw γ).map
      (fun h => shift h (γ⁻¹ * Real.log (A / sphereArea γ h))) := by
  rw [tiltedShapeLaw_eq_normalize hγ]
  unfold sphereAt withSize maximumZeroLaw tiltExponent
  rw [radialDrift_eq hγ.1.ne']
  rfl

theorem centering_identity {γ A : ℝ} (hγ : γ ∈ Ioo 0 2) (hA : 0 < A) :
    γ⁻¹ * Real.log (1 / A) + centeringConstant γ =
      -(γ⁻¹ * Real.log (A / areaDivisor γ)) := by
  rw [centeringConstant, one_div, Real.log_inv,
    Real.log_div hA.ne' (areaDivisor_pos hγ.2).ne']
  ring

/-- The exact formula (2.3) for the existing MoT sphere, with a finite
nonzero normalizing moment and a genuine probability law. -/
theorem unit_area_disintegration {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
    (0 < tiltMoment γ ∧ tiltMoment γ < ⊤) ∧
    IsProbabilityMeasure (tiltedShapeLaw γ) ∧
    (sphereAt γ (4 - γ ^ 2) 1).map (fun h => shift h (centeringConstant γ)) =
      (tiltedShapeLaw γ).map (centeredRepresentative γ) := by
  refine ⟨⟨tiltMoment_pos hγ, tiltMoment_lt_top hγ⟩,
    tiltedShapeLaw_probability hγ, ?_⟩
  have h₁ : Measurable (fun h : PlaneField =>
      shift h (γ⁻¹ * Real.log (1 / sphereArea γ h))) :=
    S04C3.meas_shift measurable_id
      ((measurable_const.div (S04C3.meas_sphere γ)).log.const_mul _)
  have h₂ : Measurable (fun h : PlaneField => shift h (centeringConstant γ)) :=
    S04C3.meas_shift measurable_id measurable_const
  rw [sphereAt_eq_tilted hγ, Measure.map_map h₂ h₁]
  apply Measure.map_congr
  filter_upwards [(tiltedShapeLaw_ac γ).ae_le
    (S04C3.sphere_pos hγ (radialDrift_pos hγ))] with h hh
  change shift (shift h _) _ = shift h _
  rw [S04C3.shift_shift, centering_identity hγ hh]
  rfl

/-- The deterministic area multiplication in Lemma 2.3. -/
theorem exp_centeringConstant {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
    Real.exp (γ * centeringConstant γ) = areaDivisor γ := by
  rw [centeringConstant, ← mul_assoc, mul_inv_cancel₀ hγ.1.ne', one_mul,
    Real.exp_log (areaDivisor_pos hγ.2)]

theorem plane_area_shift {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
    ∀ᵐ h ∂maximumZeroLaw γ, ∀ b : ℝ,
      planeArea γ (shift h b) = ENNReal.ofReal (Real.exp (γ * b)) • planeArea γ h := by
  filter_upwards [S04C3.ae_zeroC
    (S03A2.area_class hγ _ _ (S04C3.zero_plane γ (radialDrift γ)))] with h H b
  unfold planeArea
  rw [S04C3.shift_rest, H.weyl _ continuousOn_const, withDensity_const]

/-- The area-one law belongs to MoT's local GFF-plus-continuous class
away from its two marks. This supplies the simultaneous Weyl rule. -/
theorem sphere_local {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
    LocGFF deletedPlane
      ((sphereAt γ (4 - γ ^ 2) 1).map (restrictField deletedPlane)) := by
  have := tiltedShapeLaw_probability hγ
  have h₁ : Measurable (fun h : PlaneField =>
      shift h (γ⁻¹ * Real.log (1 / sphereArea γ h))) :=
    S04C3.meas_shift measurable_id
      ((measurable_const.div (S04C3.meas_sphere γ)).log.const_mul _)
  have hbase : LocGFF deletedPlane
      ((tiltedShapeLaw γ).map (restrictField deletedPlane)) :=
    S03S2.loc_mono (S04C3.zero_plane γ (radialDrift γ))
      ((tiltedShapeLaw_ac γ).map S03A6B.meas_rest)
  have H := S03S2.locGFF_add' (P := tiltedShapeLaw γ)
    (h := restrictField deletedPlane)
    (u := fun h _ => γ⁻¹ * Real.log (1 / sphereArea γ h))
    S03A6B.meas_rest.aemeasurable
    (fun _ => (measurable_const.div (S04C3.meas_sphere γ)).log.const_mul _)
    (fun _ => continuousOn_const) hbase
  rw [sphereAt_eq_tilted hγ, Measure.map_map S03A6B.meas_rest h₁]
  convert H using 2
  funext h
  exact S04C3.shift_rest h _

theorem shifted_area_measure {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
    ∀ᵐ h ∂sphereAt γ (4 - γ ^ 2) 1,
      planeArea γ (shift h (centeringConstant γ)) =
        ENNReal.ofReal (areaDivisor γ) • planeArea γ h ∧
      IGBlueprint.normalize (planeArea γ (shift h (centeringConstant γ))) =
        IGBlueprint.normalize (planeArea γ h) := by
  filter_upwards [ae_of_ae_map S03A6B.meas_rest.aemeasurable
    (S03A2.area_class hγ _ _ (sphere_local hγ))] with h H
  have hh : planeArea γ (shift h (centeringConstant γ)) =
      ENNReal.ofReal (areaDivisor γ) • planeArea γ h := by
    unfold planeArea
    rw [S04C3.shift_rest, H.weyl _ continuousOn_const, withDensity_const,
      exp_centeringConstant hγ]
  refine ⟨hh, ?_⟩
  rw [hh, normalize_smul _ (ENNReal.ofReal_pos.2 (areaDivisor_pos hγ.2)).ne'
    ENNReal.ofReal_ne_top]

end CriticalFK.F12
