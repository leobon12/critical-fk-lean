import CriticalFK.P54GlobalGood
import CriticalFK.P54EndArea

/-! Genuine signed derivative integrals at every positive radius. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P54
open S01

theorem planeSample_ae_state (hends : S01.P2_6_ends) {R : ST2.State → Prop}
    (hR : ∀ᵐ p ∂planeSampleLaw, R (endMarkedState (p.1, pt p.2))) :
    ∀ᵐ s ∂(ST2.Pcrit : Measure ST2.State), R s := by
  letI : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn ⊤
  letI : PolishSpace MoT.HalfPath := LQGMetric.polishSpace_continuousMap _ _
  letI : MetricSpace ST2.Sphere := Lib.CurveBorel.sphMetric
  letI : SecondCountableTopology ST2.Sphere := Lib.CurveBorel.sph_secondCountable
  letI : MetricSpace ST2.SphereProbability := TopologicalSpace.metrizableSpaceMetric _
  letI : CompleteSpace ST2.SphereProbability := complete_of_compact
  letI : BorelSpace ST2.State := ⟨rfl⟩
  have hs : AEMeasurable (fun p : ShapeSample × ℂ => endMarkedState (p.1, pt p.2))
      planeSampleLaw :=
    (planeSampleLaw_map_sphere.symm ▸ hends.2.1).comp_measurable
      (measurable_fst.prodMk (P49.measurable_pt.comp measurable_snd))
  letI : IsProbabilityMeasure planeSampleLaw :=
    (Measure.isProbabilityMeasure_map_iff hs).mp (by rw [planeSample_state_law hends]; infer_instance)
  rw [← planeSample_state_law hends]
  exact MoT.S15O3.ae_map_law hs hR

theorem derivativeDensity_locallyIntegrable {h : PlaneField} (ε : ℝ)
    (hb : ∀ z₀ : ℂ, ∃ δ > 0, ∃ M : ℝ, ∀ᵐ z ∂(volume : Measure ℂ), z ∈ ball z₀ δ →
      |LQGMetric.circleAvg h ε z| ≤ M) :
    LocallyIntegrable (fun z => ST2.derivativeDensity h ε z) := by
  have hc : Measurable (fun z : ℂ => LQGMetric.circleAvg h ε z) :=
    LQGMetric.measurable_circleAvg.comp (f := fun z : ℂ => (h, ε, z))
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hm : Measurable (fun z : ℂ => ST2.derivativeDensity h ε z) := by
    unfold ST2.derivativeDensity
    exact ((measurable_const.sub hc).mul_const _).mul ((hc.const_mul 2).exp)
  intro z₀
  obtain ⟨δ, hδ, M, hM⟩ := hb z₀
  refine ⟨ball z₀ δ, ball_mem_nhds z₀ hδ, ?_⟩
  refine Measure.integrableOn_of_bounded
    (M := (|2 * Real.log (1 / ε)| + |M|) * ε ^ 2 * Real.exp (2 * |M|))
    measure_ball_lt_top.ne hm.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_ball).2 (hM.mono fun z hz hzb => ?_)
  have hca : |LQGMetric.circleAvg h ε z| ≤ |M| := (hz hzb).trans (le_abs_self M)
  have hpre : |2 * Real.log (1 / ε) - LQGMetric.circleAvg h ε z| ≤
      |2 * Real.log (1 / ε)| + |M| :=
    (abs_sub _ _).trans (add_le_add le_rfl hca)
  have hexp : Real.exp (2 * LQGMetric.circleAvg h ε z) ≤ Real.exp (2 * |M|) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hca) (by norm_num))
  unfold ST2.derivativeDensity
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ε),
    abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul (mul_le_mul_of_nonneg_right hpre (sq_nonneg ε)) hexp
    (Real.exp_pos _).le (by positivity)

theorem derivative_approximants_integrable (h26 : S01.P2_6) (hends : S01.P2_6_ends)
    (h22 : S01.L2_2) (φ : C(ℂ, ℝ)) (hφ : HasCompactSupport φ)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᵐ s ∂(ST2.Pcrit : Measure ST2.State), Integrable
      (fun z => φ z * ST2.derivativeDensity (ST2.localField 2 s.1) ε z) volume := by
  apply planeSample_ae_state hends
  filter_upwards [planeSampleLaw_nonzero h26 h22,
    planeSampleLaw_ae_shape h26 criticalCylinder_sphereGood] with p hp hg
  have hf := (ST2.normalizingMap_spec (end_marks_distinct hp)).1
  have ht := ST2.recoordinate_spec 2 (criticalCylinderState p.1).1
    (ST2.normalizingMap ![pt 0, pt p.2, pole]) hf
  have hb : ∀ z₀ : ℂ, ∃ δ > 0, ∃ M : ℝ, ∀ᵐ z ∂(volume : Measure ℂ), z ∈ ball z₀ δ →
      |LQGMetric.circleAvg (ST2.localField 2 (endMarkedState (p.1, pt p.2)).1) ε z| ≤ M :=
    fun z₀ => P240.local_bound hg hf ht hε z₀
  simpa only [smul_eq_mul] using
    (derivativeDensity_locallyIntegrable ε hb).integrable_smul_left_of_hasCompactSupport
      φ.continuous hφ

end CriticalFK.P54
