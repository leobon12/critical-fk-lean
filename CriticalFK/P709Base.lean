import CriticalFK.P602Plan

/-! Sampling and the assembly of the two window marginals. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P709
open S49 P602

def logTotal (ω : S01.ShapeSample) : ℝ := Real.log (S01.criticalTotal ω).toReal

def windowHeight (p : ℝ × S01.ShapeSample) : ℝ × S01.ShapeSample :=
  ((p.1 - logTotal p.2) / 2, p.2)

theorem measurable_logTotal : Measurable logTotal :=
  (P47.measurable_criticalTotal P51.measurable_lateralCritical).ennreal_toReal.log

theorem measurable_windowHeight : Measurable windowHeight :=
  ((measurable_fst.sub (measurable_logTotal.comp measurable_snd)).div_const 2).prodMk
    measurable_snd

theorem normalizedArea_probability : ∀ᵐ ω ∂S01.shapeLaw,
    IsProbabilityMeasure (S01.normalizedCylinderArea ω) := by
  filter_upwards [total_positiveFinite] with ω hω
  refine ⟨?_⟩
  change (S01.criticalTotal ω)⁻¹ * S01.criticalTotal ω = 1
  exact ENNReal.inv_mul_cancel hω.1.ne' hω.2.ne

theorem planeSample_fst : P54.planeSampleLaw.map Prod.fst = S01.shapeLaw := by
  ext E hE
  rw [Measure.map_apply measurable_fst hE, P54.planeSampleLaw,
    Measure.bind_apply (measurable_fst hE) P54.measurable_planeSampleKernel.aemeasurable]
  calc
    _ = ∫⁻ ω, E.indicator (fun _ => (1 : ℝ≥0∞)) ω ∂S01.shapeLaw := by
      apply lintegral_congr_ae
      filter_upwards [normalizedArea_probability] with ω hp
      have := hp
      rw [P54.oneKernel, Measure.map_apply measurable_prodMk_left (measurable_fst hE)]
      by_cases hω : ω ∈ E <;> simp [hω, Set.preimage, Set.indicator]
    _ = _ := by simp only [lintegral_indicator hE, lintegral_one, Measure.restrict_apply_univ]

theorem planeSample_probability : IsProbabilityMeasure P54.planeSampleLaw :=
  (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mp
    (by rw [planeSample_fst]; infer_instance)

theorem windowSamples_shape :
    windowSamples.map (fun p => (p.1, p.2.1)) =
      (volume.restrict (Icc (0 : ℝ) 1)).prod S01.shapeLaw := by
  have := planeSample_probability
  change windowSamples.map (Prod.map id Prod.fst) = _
  rw [windowSamples, ← Measure.map_prod_map _ _ measurable_id measurable_fst,
    Measure.map_id, planeSample_fst]

theorem windowSamples_snd : windowSamples.map Prod.snd = P54.planeSampleLaw := by
  have := planeSample_probability
  simp [windowSamples, Measure.map_snd_prod]

theorem aemeasurable_planeState (hends : S01.P2_6_ends) :
    AEMeasurable (fun p : S01.ShapeSample × ℂ => S01.endMarkedState (p.1, pt p.2))
      P54.planeSampleLaw :=
  (P54.planeSampleLaw_map_sphere.symm ▸ hends.2.1).comp_measurable
    (measurable_fst.prodMk (P49.measurable_pt.comp measurable_snd))

theorem aemeasurable_windowReadout (hends : S01.P2_6_ends) :
    AEMeasurable windowReadout windowSamples := by
  have := planeSample_probability
  exact ((measurable_twoEndedAt.comp (measurable_windowHeight.comp
    (measurable_fst.prodMk measurable_snd.fst))).aemeasurable).prodMk
      (measurable_snd.snd.aemeasurable.prodMk (aemeasurable_planeState hends).comp_snd)

/-- Compiled outline: sampling is already integrated out. The only remaining
input is the affine height change restricted to the area window. -/
theorem Gap3_from_height_window
    (hheight : ((volume.restrict (Icc (0 : ℝ) 1)).prod S01.shapeLaw).map windowHeight =
      heightLaw.restrict (twoEndedAt ⁻¹' {h | (mass 2 h).toReal ∈ Icc 1 (Real.exp 1)})) :
    P602.Gap3 := by
  intro hends
  have hr := aemeasurable_windowReadout hends
  constructor
  · rw [windowCoupling, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hr]
    change windowSamples.map
      ((twoEndedAt ∘ windowHeight) ∘ (fun p => (p.1, p.2.1))) = _
    rw [← Measure.map_map (measurable_twoEndedAt.comp measurable_windowHeight)
      (measurable_fst.prodMk measurable_snd.fst), windowSamples_shape,
      ← Measure.map_map measurable_twoEndedAt measurable_windowHeight, hheight]
    exact (Measure.restrict_map measurable_twoEndedAt
      (measurable_massReal measurableSet_Icc)).symm
  · rw [windowCoupling,
      AEMeasurable.map_map_of_aemeasurable measurable_snd.snd.aemeasurable hr]
    change windowSamples.map
      ((fun p : S01.ShapeSample × ℂ => S01.endMarkedState (p.1, pt p.2)) ∘ Prod.snd) = _
    have hs : AEMeasurable
        (fun p : S01.ShapeSample × ℂ => S01.endMarkedState (p.1, pt p.2))
        (windowSamples.map Prod.snd) := by
      rw [windowSamples_snd]
      exact aemeasurable_planeState hends
    rw [← hs.map_map_of_aemeasurable measurable_snd.aemeasurable,
      windowSamples_snd, P54.planeSample_state_law hends]

end CriticalFK.P709
