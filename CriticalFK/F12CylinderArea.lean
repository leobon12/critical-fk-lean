import CriticalFK.F12ShapeArea

/-! The normalizing height gives the asserted area measure, not just its mass. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal
namespace CriticalFK.F12

theorem charged_shift (q b : ℝ) (h : S01.CylinderField) :
    S01.chargedCylinder q (shift h b) = shift (S01.chargedCylinder q h) b := by
  apply S03S2.fext
  intro φ
  simp only [S01.chargedCylinder, ContinuousLinearMap.sub_apply, S03F1.shift_eval]
  ring

theorem shape_centered_restriction (γ : ℝ) : ∀ᵐ ω ∂S01.shapeLaw,
    restrictField deletedPlane (S01.centeredPlaneField γ ω) =
      S01.chargedCylinder (ST2.QGamma γ) (S01.cylinderField γ ω) := by
  filter_upwards [shape_restriction γ (S01.drift γ)] with ω hω
  rw [S01.centeredPlaneField, S04C3.shift_rest, hω, S01.cylinderField, charged_shift]
  rfl

theorem shape_weyl {γ : ℝ} (hγ : γ ∈ Ioo 0 2) : ∀ᵐ ω ∂S01.shapeLaw,
    ∀ b : ℝ, planeArea γ (shift (S01.planeShape γ (S01.drift γ) ω) b) =
      ENNReal.ofReal (Real.exp (γ * b)) • planeArea γ (S01.planeShape γ (S01.drift γ) ω) := by
  have h := plane_area_shift hγ
  rw [← shapeLaw_map_planeShape γ] at h
  exact ae_of_ae_map (planeShape_aemeasurable γ _) h

theorem exp_normalizing_height {γ : ℝ} (hγ : 0 < γ) {L : ℝ≥0∞}
    (hL : S01.positiveFinite L) :
    ENNReal.ofReal (Real.exp (γ * (-Real.log L.toReal / γ))) = L⁻¹ := by
  have hpos := ENNReal.toReal_pos hL.1.ne' hL.2.ne
  rw [mul_div_cancel₀ _ hγ.ne', Real.exp_neg, Real.exp_log hpos,
    ENNReal.ofReal_inv_of_pos hpos, ENNReal.ofReal_toReal hL.2.ne]

theorem centered_shape_area {γ : ℝ} (hγ : γ ∈ Ioo 0 2) : ∀ᵐ ω ∂S01.shapeLaw,
    S01.positiveFinite (S01.L_gamma γ ω) ∧
    planeArea γ (S01.centeredPlaneField γ ω) =
      (S01.L_gamma γ ω)⁻¹ • planeArea γ (S01.planeShape γ (S01.drift γ) ω) ∧
    S01.cylinderChaos γ (S01.cylinderField γ ω) =
      (S01.L_gamma γ ω)⁻¹ • S01.shapeMeasure γ (S01.drift γ) ω ∧
    qArea γ (S01.chargedCylinder (ST2.QGamma γ) (S01.cylinderField γ ω)) univ =
      ENNReal.ofReal (areaDivisor γ) := by
  filter_upwards [shape_mass γ hγ, shape_weyl hγ, shape_area γ,
    shape_centered_restriction γ] with ω hL hw ha hr
  have hc : planeArea γ (S01.centeredPlaneField γ ω) =
      (S01.L_gamma γ ω)⁻¹ • planeArea γ (S01.planeShape γ (S01.drift γ) ω) := by
    rw [S01.centeredPlaneField, hw, exp_normalizing_height hγ.1 hL.1]
  have he : S01.cylinderChaos γ (S01.cylinderField γ ω) =
      (S01.L_gamma γ ω)⁻¹ • S01.shapeMeasure γ (S01.drift γ) ω := by
    rw [ha, smul_comm]
    rw [← hc]
    unfold S01.cylinderChaos S01.normalizedChaos planeArea
    rw [hr]
    rfl
  refine ⟨hL.1, hc, he, ?_⟩
  have ht := congrArg (fun μ : Measure ℂ => μ univ) he
  simp only [S01.cylinderChaos, S01.normalizedChaos, Measure.smul_apply, smul_eq_mul] at ht
  change (ENNReal.ofReal (areaDivisor γ))⁻¹ *
    qArea γ (S01.chargedCylinder (ST2.QGamma γ) (S01.cylinderField γ ω)) univ =
    (S01.L_gamma γ ω)⁻¹ * S01.L_gamma γ ω at ht
  rw [ENNReal.inv_mul_cancel hL.1.1.ne' hL.1.2.ne] at ht
  have hd := ENNReal.ofReal_pos.2 (areaDivisor_pos hγ.2)
  have := congrArg (fun x => ENNReal.ofReal (areaDivisor γ) * x) ht
  simpa only [← mul_assoc, ENNReal.mul_inv_cancel hd.ne' ENNReal.ofReal_ne_top,
    one_mul, mul_one] using this

theorem nearTwo_of_subcritical {F : ℝ → Prop} (h : ∀ γ ∈ Ioo (0 : ℝ) 2, F γ) :
    S01.NearTwo F := by
  refine ⟨3 / 2, ⟨?_, by norm_num⟩, fun γ hγ => h γ ⟨by linarith [hγ.1], hγ.2⟩⟩
  exact (Real.sqrt_lt' (by norm_num)).2 (by norm_num)

theorem E2_3_of : S01.E2_3 := by
  apply nearTwo_of_subcritical
  intro γ hγ
  have he : S01.tiltPower γ = 4 / γ ^ 2 - 1 := by
    unfold S01.tiltPower S01.drift
    field_simp [hγ.1.ne']
    ring
  refine ⟨he, tiltExponent_pos hγ, shape_tilt_probability hγ,
    ?_, ?_, ?_⟩
  · rw [S01.positiveFinite, shape_tiltNormalizer hγ]
    exact ⟨tiltMoment_pos hγ, tiltMoment_lt_top hγ⟩
  · intro ω
    simp only [S01.tiltDensity, S01.tiltWeight, S01.tiltNormalizer, he]
  · filter_upwards [centered_shape_area hγ] with ω hω
    exact ⟨hω.1, rfl, hω.2.2.2, hω.2.2.1⟩

end CriticalFK.F12
