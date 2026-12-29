import CriticalFK.P05CircleNested
import MinkowskiContent.Killed.Drift

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open LQGMetric CircleAvg DFGPS

namespace CriticalFK.P05

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → DistC} {H : ℝ → ℂ → Ω → ℝ}

def radialPath (hH : IsCircleAvgVersion h P H) (w : ℂ) (ω : Ω) : C(ℝ≥0, ℝ) :=
  ⟨fun t => H (Real.exp (-(t : ℝ))) w ω - H 1 w ω,
    ((hH.cont ω).comp_continuous
      (show Continuous (fun t : ℝ≥0 => (Real.exp (-(t : ℝ)), w)) by fun_prop)
      (fun t => ⟨Real.exp_pos _, mem_univ _⟩)).sub continuous_const⟩

lemma measurable_radialPath (hH : IsCircleAvgVersion h P H)
    (hm : ∀ r, 0 < r → ∀ z, Measurable (H r z)) (w : ℂ) :
    Measurable (radialPath hH w) :=
  ContinuousMap.measurable_iff_eval.2 fun t =>
    (hm _ (Real.exp_pos _) _).sub (hm _ one_pos _)

lemma radialPath_brownian (hh : IsWholePlaneGFF h P)
    (hH : IsCircleAvgVersion h P H) (w : ℂ) :
    IsPreBrownianReal (fun t ω => radialPath hH w ω t) P := by
  have hG := hH.isGaussianProcess hh (fun t : ℝ≥0 =>
    ((⟨Real.exp (-(t : ℝ)), Real.exp_pos _⟩, w),
      (⟨1, show 0 < (1 : ℝ) by norm_num⟩, w)))
  refine hG.isPreBrownianReal_of_covariance
    (fun t => hH.integral_sub hh (Real.exp_pos _) one_pos w w) ?_
  intro s t hst
  rw [covariance_congr_ae (hH.sub_ae_eq (Real.exp_pos _) one_pos w w)
    (hH.sub_ae_eq (Real.exp_pos _) one_pos w w),
    covariance_cInc hh (Real.exp_pos _) one_pos (Real.exp_pos _) one_pos,
    incCov_brownian w s t hst]

/-- Continuous pre-Brownian motion has the canonical Wiener law. -/
lemma map_eq_wiener_of_preBrownian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : Ω → C(ℝ≥0, ℝ)}
    (hm : Measurable B) (hb : IsPreBrownianReal (fun t ω => B ω t) P) :
    P.map B = BouRabeeGwynne.realWienerLaw := by
  have : IsProbabilityMeasure (P.map B) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  apply LBMHigherDim.DMS.ext_law_nnreal
  intro I
  rw [Measure.map_map (LBMHigherDim.DMS.measurable_finsetRestrict I) hm,
    (BouRabeeGwynne.isBrownianReal_realWienerLaw.toIsPreBrownianReal.hasLaw I).map_eq]
  exact (hb.hasLaw I).map_eq

lemma map_neg_radialPath (hh : IsWholePlaneGFF h P)
    (hH : IsCircleAvgVersion h P H)
    (hm : ∀ r, 0 < r → ∀ z, Measurable (H r z)) (w : ℂ) :
    P.map (fun ω => -radialPath hH w ω) = BouRabeeGwynne.realWienerLaw := by
  have := hh.gaussian.isProbabilityMeasure
  exact map_eq_wiener_of_preBrownian
    (ContinuousMap.measurable_iff_eval.2 fun t =>
      ((hm _ (Real.exp_pos _) _).sub (hm _ one_pos _)).neg)
    (radialPath_brownian hh hH w).neg

end CriticalFK.P05
