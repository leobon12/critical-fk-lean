import CriticalFK.P05Maximum
import LQGMetric.Papers.DFGPS.L2_3Tail
import LQGMetric.Field.ExistGM

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open LQGMetric SupTail

namespace CriticalFK.P05

lemma circle_average_version_gaussian {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → DistC} {H : ℝ → ℂ → Ω → ℝ}
    (hX : IsNormalizedWPGFF X P) (hH : DFGPS.IsCircleAvgVersion X P H) :
    LQGDimension.IsGFFCircleAverage H P := by
  obtain ⟨H₀, hG₀, _, he⟩ := CircleAvg.exists_isGFFCircleAverage_normalized hX
  have hae : ∀ r, 0 < r → ∀ z, H r z =ᵐ[P] H₀ r z :=
    fun r hr z => (hH.ae_eq r hr z).trans (he r hr z).symm
  refine ⟨hG₀.isProbabilityMeasure, ?_, ?_, ?_, ?_⟩
  · exact hG₀.isGaussianProcess.congr fun p => (hae p.1 p.1.2 p.2).symm
  · intro r hr z
    rw [integral_congr_ae (hae r hr z)]
    exact hG₀.integral_eq_zero r hr z
  · intro r hr s hs z w
    rw [CircleAvg.covariance_congr_ae (hae r hr z) (hae s hs w)]
    exact hG₀.covariance_eq r hr s hs z w
  · intro r hr ω
    exact (hH.cont ω).comp_continuous (continuous_const.prodMk continuous_id)
      fun z => ⟨hr, mem_univ z⟩

open CircleAvg Metric in
lemma circle_cov_upper {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (z w : ℂ) :
    circCov z r w s ≤ Real.log (max s (‖z - w‖ + r)) := by
  refine Real.circleAverage_mono_on_of_le_circle
    ((continuous_circLog hs.ne' w).continuousOn.circleIntegrable') fun x hx => ?_
  rw [mem_sphere_iff_norm, abs_of_pos hr] at hx
  rw [circLog_eq_log_max hs]
  refine Real.log_le_log (lt_max_of_lt_left hs) (max_le_max le_rfl ?_)
  calc ‖w - x‖ = ‖(w - z) - (x - z)‖ := by congr 1; abel
    _ ≤ ‖w - z‖ + ‖x - z‖ := norm_sub_le _ _
    _ = ‖z - w‖ + r := by rw [hx, norm_sub_rev]

/-- The logarithmic correction for an actual whole-plane GFF, with all
analytic covariance estimates discharged by the circle-average library. -/
theorem whole_plane_maximum {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → DistC} {H : ℝ → ℂ → Ω → ℝ}
    (hX : IsNormalizedWPGFF X P) (hH : DFGPS.IsCircleAvgVersion X P H) :
    ∃ K : ℝ, 0 < K ∧
      Tendsto (fun r => P {ω | ∃ z ∈ ferniqueBox 0 1,
        2 * Real.log r⁻¹ + K * Real.log (Real.log r⁻¹) < H r z ω})
        (𝓝[>] 0) (𝓝 0) := by
  let : IsProbabilityMeasure P := hX.1.gaussian.isProbabilityMeasure
  have hG := circle_average_version_gaussian hX hH
  refine maximum_of_covariance_bounds P H 2 (2 * Real.log 5) (by norm_num)
    (by positivity) ?_ ?_ ?_ ?_ ?_
  · intro r hr
    exact hG.isGaussianProcess.comp_right (fun z => (⟨r, hr.1⟩, z))
  · intro r hr z
    exact hG.integral_eq_zero r hr.1 z
  · intro r hr ω
    exact (hG.continuous r hr.1 ω).continuousOn
  · intro r hr z hz
    have hz0 : (0 : ℂ) ∈ ferniqueBox 0 1 := mem_ferniqueBox_self (by norm_num)
    have hn : ‖z‖ ≤ 4 := by
      have := DGo.norm_sub_le_of_mem_ferniqueBox hz hz0
      simpa only [sub_zero] using this.trans (by norm_num)
    have hm : AEMeasurable (H r z) P := (hG.isGaussianProcess.comp_right
      (fun z => ((⟨r, hr.1⟩ : Ioi (0 : ℝ)), z))).aemeasurable z
    rw [← covariance_self hm, hG.covariance_eq r hr.1 r hr.1 z z, Real.log_inv]
    rw [CircleAvg.gffCircleCov_eq_incCov hr.1 hr.1]
    unfold CircleAvg.incCov
    have hself : CircleAvg.circCov z r z r = Real.log r := by
      rw [CircleAvg.circCov_center z hr.1 r hr.1]
      simp [hr.1.ne']
    have hone : CircleAvg.circCov 0 1 0 1 = 0 := by
      rw [CircleAvg.circCov_center 0 one_pos 1 one_pos]
      simp
    have h1 : CircleAvg.circCov z r 0 1 ≤ Real.log 5 :=
      (circle_cov_upper hr.1 one_pos z 0).trans
        (Real.log_le_log (lt_max_of_lt_left one_pos)
          (max_le (by norm_num) (by rw [sub_zero]; linarith [hr.2])))
    have h2 : CircleAvg.circCov 0 1 z r ≤ Real.log 5 := by
      rw [CircleAvg.circCov_comm one_pos hr.1]
      exact h1
    rw [hself, hone]
    linarith
  · intro r hr z _ w _ _
    have h := hH.integral_sq_sub hX.1 hr.1 hr.1 w z
    simpa only [sub_self, abs_zero, zero_add, min_self, norm_sub_rev,
      mul_div_assoc] using h

end CriticalFK.P05
