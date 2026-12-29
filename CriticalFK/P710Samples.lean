import CriticalFK.P710Transfer
import CriticalFK.P710Pathwise

/-! Shape events, measurable readout, and the window sample identity. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P710
open S01 S49 P602

theorem planeSample_fst : P54.planeSampleLaw.map Prod.fst = shapeLaw := by
  ext E hE
  rw [Measure.map_apply measurable_fst hE, P54.planeSampleLaw,
    Measure.bind_apply (measurable_fst hE) P54.measurable_planeSampleKernel.aemeasurable]
  calc
    _ = ∫⁻ ω, E.indicator (fun _ => (1 : ℝ≥0∞)) ω ∂shapeLaw := by
      apply lintegral_congr_ae
      filter_upwards [P602.total_positiveFinite] with ω hp
      letI := normalizedArea_probability hp
      rw [P54.oneKernel, Measure.map_apply measurable_prodMk_left (measurable_fst hE)]
      by_cases hω : ω ∈ E <;> simp [hω, Set.preimage, Set.indicator]
    _ = _ := by simp only [lintegral_indicator hE, lintegral_one, Measure.restrict_apply_univ]

theorem planeSample_ae_shape {R : ShapeSample → Prop} (hr : ∀ᵐ ω ∂shapeLaw, R ω) :
    ∀ᵐ p ∂P54.planeSampleLaw, R p.1 := by
  rw [← planeSample_fst] at hr
  exact ae_of_ae_map measurable_fst.aemeasurable hr

theorem planeSample_nonzero (hends : S01.P2_6_ends) :
    ∀ᵐ p ∂P54.planeSampleLaw, p.2 ≠ 0 := by
  have h := hends.2.2.1
  rw [← P54.planeSampleLaw_map_sphere] at h
  have h' := ae_of_ae_map
    (measurable_fst.prodMk (P49.measurable_pt.comp measurable_snd)).aemeasurable h
  filter_upwards [h'] with p hp
  exact fun hz => hp.1 (congrArg pt hz)

theorem windowReadout_aemeasurable (hends : S01.P2_6_ends) :
    AEMeasurable windowReadout windowSamples := by
  letI := planeSample_probability hends
  have hs : AEMeasurable (fun p : ShapeSample × ℂ => endMarkedState (p.1, pt p.2))
      P54.planeSampleLaw :=
    (P54.planeSampleLaw_map_sphere.symm ▸ hends.2.1).comp_measurable
      (measurable_fst.prodMk (P49.measurable_pt.comp measurable_snd))
  have hs' := hs.comp_quasiMeasurePreserving
    (Measure.quasiMeasurePreserving_snd
      (μ := volume.restrict (Icc (0 : ℝ) 1)) (ν := P54.planeSampleLaw))
  have hL : Measurable (fun p : ℝ × (ShapeSample × ℂ) =>
      Real.log (criticalTotal p.2.1).toReal) :=
    ((P47.measurable_criticalTotal P51.measurable_lateralCritical).comp
      measurable_snd.fst).ennreal_toReal.log
  have hm : Measurable (fun p : ℝ × (ShapeSample × ℂ) =>
      twoEndedAt ((p.1 - Real.log (criticalTotal p.2.1).toReal) / 2, p.2.1)) :=
    P602.measurable_twoEndedAt.comp
      (((measurable_fst.sub hL).div_const 2).prodMk measurable_snd.fst)
  exact hm.aemeasurable.prodMk (measurable_snd.snd.aemeasurable.prodMk hs')

theorem windowSamples_stateOf (hends : S01.P2_6_ends) :
    ∀ᵐ p ∂windowSamples,
      StateOf (windowReadout p).1 (windowReadout p).2.1 (windowReadout p).2.2 := by
  letI := planeSample_probability hends
  have h : ∀ᵐ p ∂P54.planeSampleLaw, ∀ m : ℝ,
      StateOf (twoEndedAt (m, p.1)) p.2 (endMarkedState (p.1, pt p.2)) := by
    filter_upwards [planeSample_nonzero hends,
      planeSample_ae_shape P602.total_positiveFinite,
      planeSample_ae_shape P602.baseArea_eq,
      planeSample_ae_shape P54.critical_round_rep] with p ha hp harea hr
    exact stateOf_twoEndedAt ha hp harea hr
  have h' := (Measure.quasiMeasurePreserving_snd
    (μ := volume.restrict (Icc (0 : ℝ) 1)) (ν := P54.planeSampleLaw)).ae h
  filter_upwards [h'] with p hp
  exact hp _

end CriticalFK.P710
