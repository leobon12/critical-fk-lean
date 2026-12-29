import CriticalFK.F12CylinderArea

/-! The S01 field-and-area disintegration of the existing unit-area sphere. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal
namespace CriticalFK.F12

def centeredAreaObservable (γ : ℝ) (h : PlaneField) : Measure ST2.Sphere :=
  ((ENNReal.ofReal (areaDivisor γ))⁻¹ • planeArea γ h).map pt

theorem measurable_centeredAreaObservable (γ : ℝ) :
    Measurable (centeredAreaObservable γ) := by
  apply (Measure.measurable_map pt OnePoint.continuous_coe.measurable).comp
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simpa only [Measure.smul_apply, smul_eq_mul, Pi.mul_def] using
    (measurable_const.mul ((Measure.measurable_coe hs).comp (S04C3.meas_plane γ)) :
      Measurable (fun h => (ENNReal.ofReal (areaDivisor γ))⁻¹ * planeArea γ h s))

theorem centeredArea_ordinary {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
    ∀ᵐ h ∂ST2.ordinarySphere γ,
      centeredAreaObservable γ (shift h (ST2.cGamma γ)) = ST2.originalArea γ h := by
  filter_upwards [shifted_area_measure hγ] with h hh
  have hc : ST2.cGamma γ = centeringConstant γ := by
    simp [ST2.cGamma, centeringConstant, areaDivisor, one_div]
  rw [centeredAreaObservable, hc, hh.1, smul_smul,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 (areaDivisor_pos hγ.2)).ne'
      ENNReal.ofReal_ne_top, one_smul]
  rfl

theorem centeredArea_shape {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
    ∀ᵐ ω ∂S01.shapeLaw,
      centeredAreaObservable γ (S01.centeredPlaneField γ ω) =
        ((S01.L_gamma γ ω)⁻¹ • S01.shapeMeasure γ (S01.drift γ) ω).map pt := by
  filter_upwards [centered_shape_area hγ, shape_area γ] with ω hω ha
  rw [centeredAreaObservable, hω.2.1, ha, smul_comm]

theorem centered_field_law {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
    (ST2.ordinarySphere γ).map (fun h => shift h (ST2.cGamma γ)) =
      (S01.tiltedShapeLaw γ).map (S01.centeredPlaneField γ) := by
  have hc : ST2.cGamma γ = centeringConstant γ := by
    simp [ST2.cGamma, centeringConstant, areaDivisor, one_div]
  have hm : AEMeasurable (S01.planeShape γ (S01.drift γ)) (S01.tiltedShapeLaw γ) :=
    (planeShape_aemeasurable γ _).mono_ac (withDensity_absolutelyContinuous _ _)
  rw [hc, show ST2.ordinarySphere γ = sphereAt γ (4 - γ^2) 1 from rfl,
    (unit_area_disintegration hγ).2.2, ← shape_tilt_map hγ,
    AEMeasurable.map_map_of_aemeasurable (measurable_centeredRepresentative γ).aemeasurable
      hm]
  exact Measure.map_congr ((withDensity_absolutelyContinuous _ _).ae_le (shape_centered hγ).symm)

theorem sphere_joint_law {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
    (ST2.ordinarySphere γ).map (fun h => (shift h (ST2.cGamma γ), ST2.originalArea γ h)) =
      (S01.tiltedShapeLaw γ).map (fun ω => (S01.centeredPlaneField γ ω,
        ((S01.L_gamma γ ω)⁻¹ • S01.shapeMeasure γ (S01.drift γ) ω).map pt)) := by
  have hG : Measurable (fun h : PlaneField => (h, centeredAreaObservable γ h)) :=
    measurable_id.prodMk (measurable_centeredAreaObservable γ)
  have h := congrArg (fun μ : Measure PlaneField => μ.map (fun h => (h, centeredAreaObservable γ h)))
    (centered_field_law hγ)
  have hs : Measurable (fun h : PlaneField => shift h (ST2.cGamma γ)) :=
    S04C3.meas_shift measurable_id measurable_const
  rw [Measure.map_map hG hs,
    AEMeasurable.map_map_of_aemeasurable hG.aemeasurable (shape_centered_aemeasurable hγ)] at h
  calc
    _ = (ST2.ordinarySphere γ).map
        (fun h => (shift h (ST2.cGamma γ), centeredAreaObservable γ (shift h (ST2.cGamma γ)))) := by
      apply Measure.map_congr
      filter_upwards [centeredArea_ordinary hγ] with h hh
      exact Prod.ext rfl hh.symm
    _ = _ := h.trans (Measure.map_congr (by
      filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le (centeredArea_shape hγ)] with ω hω
      exact Prod.ext rfl hω))

theorem L2_3_of : S01.L2_3 := by
  apply nearTwo_of_subcritical
  intro γ hγ
  refine ⟨shape_tilt_probability hγ, (shape_mass γ hγ).mono (fun _ h => h.1),
    ?_, shape_centered_aemeasurable hγ, sphere_joint_law hγ⟩
  rw [S01.positiveFinite, shape_tiltNormalizer hγ]
  exact ⟨tiltMoment_pos hγ, tiltMoment_lt_top hγ⟩

end CriticalFK.F12
