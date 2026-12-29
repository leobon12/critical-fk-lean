import CriticalFK.F12ShapeBridge

/-! Area and power-bias transport from MoT fields to S01 shape samples. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal
namespace CriticalFK.F12

theorem shape_area (γ : ℝ) : ∀ᵐ ω ∂S01.shapeLaw,
    S01.shapeMeasure γ (S01.drift γ) ω =
      (ENNReal.ofReal (areaDivisor γ))⁻¹ •
        planeArea γ (S01.planeShape γ (S01.drift γ) ω) := by
  filter_upwards [shape_restriction γ (S01.drift γ)] with ω hω
  unfold S01.shapeMeasure S01.cylinderChaos S01.normalizedChaos planeArea
  rw [hω]
  rfl

theorem shape_mass (γ : ℝ) (hγ : γ ∈ Ioo 0 2) : ∀ᵐ ω ∂S01.shapeLaw,
    S01.positiveFinite (S01.L_gamma γ ω) ∧
    S01.L_gamma γ ω = ENNReal.ofReal
      (normalizedSphereMass γ (S01.planeShape γ (S01.drift γ) ω)) := by
  have hp := S04C3.tot_pos hγ (radialDrift γ)
  have hf := S04C3.tot_fin hγ (radialDrift_pos hγ)
  change ∀ᵐ h ∂maximumZeroLaw γ, _ at hp hf
  rw [← shapeLaw_map_planeShape γ] at hp hf
  filter_upwards [shape_area γ,
    ae_of_ae_map (planeShape_aemeasurable γ _) hp,
    ae_of_ae_map (planeShape_aemeasurable γ _) hf] with ω hω hp hf
  have hd : 0 < ENNReal.ofReal (areaDivisor γ) :=
    ENNReal.ofReal_pos.2 (areaDivisor_pos hγ.2)
  have he : S01.L_gamma γ ω = ENNReal.ofReal
      (normalizedSphereMass γ (S01.planeShape γ (S01.drift γ) ω)) := by
    rw [S01.L_gamma, hω, Measure.smul_apply, smul_eq_mul,
      normalizedSphereMass, sphereArea, ENNReal.ofReal_div_of_pos (areaDivisor_pos hγ.2),
      ENNReal.ofReal_toReal hf.ne, div_eq_mul_inv, mul_comm]
  refine ⟨?_, he⟩
  rw [he]
  exact ⟨ENNReal.ofReal_pos.2 (div_pos (ENNReal.toReal_pos hp.ne' hf.ne)
    (areaDivisor_pos hγ.2)), ENNReal.ofReal_lt_top⟩

theorem shape_tiltNormalizer {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
    S01.tiltNormalizer γ = tiltMoment γ := by
  unfold S01.tiltNormalizer S01.tiltWeight tiltMoment
  rw [← shapeLaw_map_planeShape γ,
    lintegral_map' ((measurable_normalizedSphereMass γ).ennreal_ofReal.pow_const _).aemeasurable
      (planeShape_aemeasurable γ _)]
  apply lintegral_congr_ae
  filter_upwards [shape_mass γ hγ] with ω hω
  rw [hω.2]
  rfl

theorem shape_tiltDensity {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
    S01.tiltDensity γ =ᵐ[S01.shapeLaw] fun ω =>
      ENNReal.ofReal (normalizedSphereMass γ (S01.planeShape γ (S01.drift γ) ω)) ^
        tiltExponent γ / tiltMoment γ := by
  filter_upwards [shape_mass γ hγ] with ω hω
  rw [S01.tiltDensity, S01.tiltWeight, hω.2, shape_tiltNormalizer hγ]
  rfl

theorem map_density {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    (P : Measure Ω) {f : Ω → X} (hf : AEMeasurable f P)
    {w : X → ℝ≥0∞} (hw : Measurable w) :
    (P.withDensity (fun ω => w (f ω))).map f = (P.map f).withDensity w := by
  have hac : P.withDensity (fun ω => w (f ω)) ≪ P := withDensity_absolutelyContinuous _ _
  ext s hs
  have hi : Measurable (s.indicator (1 : X → ℝ≥0∞)) := measurable_one.indicator hs
  have hd := lintegral_withDensity_eq_lintegral_mul₀
      (hw.comp_aemeasurable hf) (hi.comp_aemeasurable hf)
  simp only [Function.comp_def] at hd
  rw [← lintegral_indicator_one hs,
    lintegral_map' hi.aemeasurable (hf.mono_ac hac), hd,
    ← lintegral_indicator_one hs,
    lintegral_withDensity_eq_lintegral_mul _ hw hi,
    lintegral_map' (hw.mul hi).aemeasurable hf]
  rfl

theorem shape_tilt_map {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
    (S01.tiltedShapeLaw γ).map (S01.planeShape γ (S01.drift γ)) = tiltedShapeLaw γ := by
  unfold S01.tiltedShapeLaw
  rw [withDensity_congr_ae (shape_tiltDensity hγ)]
  rw [map_density _ (planeShape_aemeasurable γ _)
    (((measurable_normalizedSphereMass γ).ennreal_ofReal.pow_const _).div_const _),
    shapeLaw_map_planeShape]
  rfl

theorem shape_tilt_probability {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
    IsProbabilityMeasure (S01.tiltedShapeLaw γ) := by
  have hm := (planeShape_aemeasurable γ (S01.drift γ)).mono_ac
    (withDensity_absolutelyContinuous S01.shapeLaw (S01.tiltDensity γ))
  apply (Measure.isProbabilityMeasure_map_iff hm).1
  change IsProbabilityMeasure ((S01.tiltedShapeLaw γ).map (S01.planeShape γ (S01.drift γ)))
  rw [shape_tilt_map hγ]
  exact tiltedShapeLaw_probability hγ

theorem shape_centered {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
    S01.centeredPlaneField γ =ᵐ[S01.shapeLaw]
      fun ω => centeredRepresentative γ (S01.planeShape γ (S01.drift γ) ω) := by
  filter_upwards [shape_mass γ hγ] with ω hω
  unfold S01.centeredPlaneField centeredRepresentative
  rw [hω.2, ENNReal.toReal_ofReal (by
    have := ENNReal.toReal_pos hω.1.1.ne' hω.1.2.ne
    rw [hω.2] at this
    exact le_of_lt ((ENNReal.ofReal_pos.1 (by rw [← hω.2]; exact hω.1.1))))]
  congr 1
  ring

theorem shape_centered_aemeasurable {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
    AEMeasurable (S01.centeredPlaneField γ) (S01.tiltedShapeLaw γ) := by
  apply AEMeasurable.mono_ac _ (withDensity_absolutelyContinuous _ _)
  exact ((measurable_centeredRepresentative γ).comp_aemeasurable
    (planeShape_aemeasurable γ _)).congr (shape_centered hγ).symm

end CriticalFK.F12
