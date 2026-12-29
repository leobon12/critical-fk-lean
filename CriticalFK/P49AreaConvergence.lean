import CriticalFK.P49StateMeasurable
import CriticalFK.P49InMeasure

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P49
open ST2 S01

theorem NearTwo.eventually {F : ℝ → Prop} (h : NearTwo F) :
    ∀ᶠ γ in 𝓝[<] (2 : ℝ), F γ := by
  obtain ⟨γ₀, hγ₀, hF⟩ := h
  filter_upwards [Ioo_mem_nhdsLT hγ₀.2] with γ hγ
  exact hF γ hγ

theorem integral_normalized_map (μ : Measure ℂ) (φ : C(Sphere, ℝ)) :
    (∫ x, φ x ∂((μ univ)⁻¹ • μ).map pt) =
      (μ univ).toReal⁻¹ * ∫ z, φ (pt z) ∂μ := by
  rw [integral_map measurable_pt.aemeasurable φ.continuous.aestronglyMeasurable,
    integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]

theorem measurable_shape_integral (γ a : ℝ) (φ : C(Sphere, ℝ)) :
    Measurable (fun ω => ∫ z, φ (pt z) ∂shapeMeasure γ a ω) := by
  unfold shapeMeasure cylinderChaos chargedCylinder
  simp only [sub_eq_add_neg]
  exact
    (P47.measurable_integral_normalizedChaos γ deletedPlane
      (φ.continuous.measurable.comp measurable_pt)).comp
      (MoT.S03S2.meas_add (P47.measurable_cylinderShape a)
        (measurable_const (a := -regular deletedPlane (fun z => QGamma γ * Real.log ‖z‖))))

theorem area_ratio_inMeasure (h25 : S01.L2_5) (φ : C(Sphere, ℝ)) :
    TendstoInMeasure shapeLaw
      (fun γ ω => (L_gamma γ ω).toReal⁻¹ * ∫ z, φ (pt z) ∂shapeMeasure γ (drift γ) ω)
      (𝓝[<] (2 : ℝ))
      (fun ω => (criticalTotal ω).toReal⁻¹ * ∫ z, φ (pt z) ∂criticalCylinderMeasure ω) := by
  have hm := inMeasure_prod h25.2.2.2.2.2.2.1 (h25.2.2.1.2.2.2 φ)
    (fun γ => (measurable_L_gamma γ).ennreal_toReal.aestronglyMeasurable)
    (fun γ => (measurable_shape_integral γ (drift γ) φ).aestronglyMeasurable)
  apply inMeasure_transform hm
  · intro γ
    exact ((measurable_L_gamma γ).ennreal_toReal.inv.mul
      (measurable_shape_integral γ (drift γ) φ)).aestronglyMeasurable
  · filter_upwards [h25.2.1] with ω hω
    intro ns _ hlim
    exact (hlim.fst_nhds.inv₀ (ENNReal.toReal_pos hω.2.2.1.1.ne' hω.2.2.1.2.ne).ne').mul hlim.snd_nhds

theorem subcritical_area_inMeasure (hE : S01.E2_5) (h25 : S01.L2_5)
    (φ : C(Sphere, ℝ)) :
    TendstoInMeasure shapeLaw
      (fun γ ω => ∫ x, φ x ∂(subcriticalCylinderState γ ω).2)
      (𝓝[<] (2 : ℝ)) (fun ω => ∫ x, φ x ∂(criticalCylinderState ω).2) := by
  apply (area_ratio_inMeasure h25 φ).congr'
  · filter_upwards [NearTwo.eventually h25.2.2.2.2.1] with γ hγ
    filter_upwards [hγ] with ω hω
    rw [subcriticalCylinderState_area hω]
    exact (integral_normalized_map (shapeMeasure γ (drift γ) ω) φ).symm
  · filter_upwards [criticalCylinderState_area_of hE] with ω he
    rw [he]
    exact (integral_normalized_map (criticalCylinderMeasure ω) φ).symm

end CriticalFK.P49
