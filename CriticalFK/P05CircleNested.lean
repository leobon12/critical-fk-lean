import LQGMetric.Papers.DFGPS.L2_3Tail
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open LQGMetric CircleAvg

namespace CriticalFK.P05

/-- Newton's theorem for two nested circles, including internal tangency. -/
lemma circCov_nested {z w : ℂ} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (h : ‖z - w‖ + r ≤ s) : circCov z r w s = Real.log s := by
  apply Real.circleAverage_const_on_circle
  intro x hx
  rw [mem_sphere_iff_norm, abs_of_pos hr] at hx
  rw [circLog_eq_log_max hs, max_eq_left]
  calc ‖w - x‖ = ‖(w - z) - (x - z)‖ := by congr 1; abel
    _ ≤ ‖w - z‖ + ‖x - z‖ := norm_sub_le _ _
    _ = ‖z - w‖ + r := by rw [hx, norm_sub_rev]
    _ ≤ s := h

/-- Inner fluctuations have zero covariance with every increment of the
concentric path outside the coarse circle. -/
lemma incCov_nested_zero {z w : ℂ} {r R s S : ℝ}
    (hr : 0 < r) (hR : 0 < R) (hRs : R ≤ s) (hsS : s ≤ S)
    (hin : ‖z - w‖ + r ≤ R) :
    incCov z r w R w s w S = 0 := by
  have hs := hR.trans_le hRs
  have hS := hs.trans_le hsS
  unfold incCov
  rw [circCov_nested hr hs (hin.trans hRs),
    circCov_nested hr hS (hin.trans (hRs.trans hsS)),
    circCov_nested hR hs (by simpa using hRs),
    circCov_nested hR hS (by simpa using hRs.trans hsS)]
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → DistC} {H : ℝ → ℂ → Ω → ℝ}

/-- Independence of the entire inner fluctuation process and the entire
coarse radial path. No conditioning on a spatial barrier occurs here. -/
theorem nested_circle_processes_independent {I J : Type*}
    (hh : IsWholePlaneGFF h P) (hH : DFGPS.IsCircleAvgVersion h P H)
    (z : I → ℂ) (r : I → ℝ) (w : ℂ) (R S : ℝ) (s : J → ℝ)
    (hr : ∀ i, 0 < r i) (hR : 0 < R)
    (hin : ∀ i, ‖z i - w‖ + r i ≤ R)
    (hs : ∀ j, R ≤ s j ∧ s j ≤ S) (hS : 0 < S) :
    IndepFun (fun ω i => H (r i) (z i) ω - H R w ω)
      (fun ω j => H (s j) w ω - H S w ω) P := by
  let f : I ⊕ J → IncIdx := Sum.elim
    (fun i => ((⟨r i, hr i⟩, z i), (⟨R, hR⟩, w)))
    (fun j => ((⟨s j, hR.trans_le (hs j).1⟩, w), (⟨S, hS⟩, w)))
  have hG : IsGaussianProcess (Sum.elim
      (fun i ω => H (r i) (z i) ω - H R w ω)
      (fun j ω => H (s j) w ω - H S w ω)) P := by
    convert hH.isGaussianProcess hh f using 1
    funext i ω
    cases i <;> rfl
  refine hG.indepFun_of_covariance_eq_zero
    (fun i => (hH.isGaussianProcess hh f).aemeasurable (.inl i))
    (fun j => (hH.isGaussianProcess hh f).aemeasurable (.inr j)) ?_
  intro i j
  rw [covariance_congr_ae (hH.sub_ae_eq (hr i) hR _ _)
    (hH.sub_ae_eq (hR.trans_le (hs j).1) hS _ _),
    covariance_cInc hh (hr i) hR (hR.trans_le (hs j).1) hS]
  exact incCov_nested_zero (hr i) hR (hs j).1 (hs j).2 (hin i)

end CriticalFK.P05
