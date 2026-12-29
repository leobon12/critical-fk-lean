import CriticalFK.P266Remark
import CriticalFK.P418Inverse
import CriticalFK.S22DefsJoint

/-! P418: the continuum clauses of U11.7b, p.212, from Theorem 1.1 (P266: no hypotheses). -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal
namespace CriticalFK.P418

theorem metric_realization (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric) (hD : ST2.IsCriticalDG ξ D) :
    ST2.CompletedMetricRealization ST2.Pcrit D (ST2.criticalMetric D) := by
  have h : ST2.CriticalSphereLaw ST2.Pcrit := by
    rw [P266.pcrit_eq]; exact P266.theorem_1_1.1.1.1
  exact Classical.epsilon_spec (p := ST2.CompletedMetricRealization ST2.Pcrit D) (h.metric ξ D hD)

/-- The distance of the first two marks. -/
def markDistance (D : ST2.DGMetric) (x : ST2.State) : ℝ :=
  ST2.criticalMetric D x.1 (ST2.standardMarks 0, ST2.standardMarks 1)

variable {ξ : Ioi (0 : ℝ)} {D : ST2.DGMetric}

theorem state_fst : Measurable (Prod.fst : ST2.State → ST2.HMinusOne) := continuous_fst.measurable

theorem state_snd : Measurable (Prod.snd : ST2.State → ST2.SphereProbability) :=
  continuous_snd.measurable

theorem markDistance_measurable (hD : ST2.IsCriticalDG ξ D) : Measurable (markDistance D) := by
  have h1 := (metric_realization ξ D hD).measurable_metric
  have h2 : Continuous fun d : ST2.SphereDistance => d (ST2.standardMarks 0, ST2.standardMarks 1) :=
    continuous_eval_const _
  exact h2.measurable.comp (h1.comp state_fst)

theorem targetDistanceLaw_eq (D : ST2.DGMetric) :
    S22.targetDistanceLaw D = (ST2.Pcrit : Measure ST2.State).map (markDistance D) := rfl

theorem target_probability (hD : ST2.IsCriticalDG ξ D) :
    IsProbabilityMeasure (S22.targetDistanceLaw D) :=
  prob_map (markDistance_measurable hD).aemeasurable

theorem marks_ne : ST2.standardMarks 0 ≠ ST2.standardMarks 1 := by
  intro h
  exact zero_ne_one (OnePoint.coe_injective h)

theorem target_pos (hD : ST2.IsCriticalDG ξ D) : ∀ᵐ z ∂S22.targetDistanceLaw D, 0 < z := by
  rw [targetDistanceLaw_eq, ae_map_iff (markDistance_measurable hD).aemeasurable measurableSet_Ioi]
  filter_upwards [(metric_realization ξ D hD).completion] with s hs
  obtain ⟨m, -, hm, -⟩ := hs
  change 0 < ST2.criticalMetric D s.1 _
  rw [← hm]
  exact (@dist_pos _ m _ _).mpr marks_ne

theorem target_response_pos (hD : ST2.IsCriticalDG ξ D) :
    0 < S22.calibrationResponse (S22.targetDistanceLaw D) 1 := by
  have := target_probability hD
  have h := P414.response_strict (target_pos hD) (zero_lt_one (α := ℝ))
  rwa [response_zero] at h

theorem response_lt_one (μ : Measure ℝ) [IsProbabilityMeasure μ] (a : ℝ) :
    S22.calibrationResponse μ a < 1 := by
  have hi := P414.integrable_tanh μ a
  have h : 0 < ∫ y, (1 - Real.tanh (a * y)) ∂μ := by
    rw [integral_pos_iff_support_of_nonneg (fun y => sub_nonneg.mpr (Real.tanh_lt_one _).le)
      ((integrable_const _).sub hi)]
    rw [show Function.support (fun y => 1 - Real.tanh (a * y)) = univ from
      eq_univ_of_forall fun y => (sub_pos.mpr (Real.tanh_lt_one _)).ne', measure_univ]
    exact one_pos
  rw [integral_sub (integrable_const _) hi] at h
  simpa [S22.calibrationResponse] using h

theorem targetMetric_measurable (hD : ST2.IsCriticalDG ξ D) (c : ℝ≥0) :
    Measurable (S22.targetMetric D c) := by
  let f : C(ℝ, ℝ≥0) := ⟨fun r => (c : ℝ).toNNReal * r.toNNReal, by fun_prop⟩
  have h : S22.targetMetric D c = (fun d : ST2.SphereDistance => f.comp d) ∘ ST2.criticalMetric D := by
    funext x; ext1 p; rfl
  rw [h]
  exact (ContinuousMap.continuous_postcomp f).measurable.comp
    (metric_realization ξ D hD).measurable_metric

theorem targetObservation_measurable (hD : ST2.IsCriticalDG ξ D) (c : ℝ≥0) :
    Measurable (S22.targetObservation D c) := by
  refine Measurable.prodMk ((ST3.jointState_measurable_iff _ _ _).mpr ⟨?_, ?_, measurable_snd⟩)
    measurable_const
  · exact state_snd.comp measurable_fst
  · exact ST3.metricGraph_continuous.measurable.comp
      ((targetMetric_measurable hD c).comp (state_fst.comp measurable_fst))

theorem target_clause (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric) (hD : ST2.IsCriticalDG ξ D) :
    IsProbabilityMeasure (S22.targetDistanceLaw D) ∧
    (∀ᵐ z ∂S22.targetDistanceLaw D, 0 < z) ∧
    0 < S22.calibrationResponse (S22.targetDistanceLaw D) 1 ∧
    S22.calibrationResponse (S22.targetDistanceLaw D) 1 < 1 ∧
    ∀ c : ℝ≥0, Measurable (S22.targetObservation D c) ∧
      IsProbabilityMeasure (S22.targetJointMeasure D c) := by
  have := target_probability hD
  exact ⟨this, target_pos hD, target_response_pos hD, response_lt_one _ _, fun c =>
    ⟨targetObservation_measurable hD c,
      prob_map (targetObservation_measurable hD c).aemeasurable⟩⟩

#print axioms target_clause
end CriticalFK.P418
