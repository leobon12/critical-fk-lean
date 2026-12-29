import CriticalFK.P05CircleNested
import IGBlueprint.Lib.N76_1FinGood
import QuantumZipper.Proofs.GFF.CoordRegHarm

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open LQGMetric CircleAvg DFGPS QuantumZipper
open IGBlueprint
open IGBlueprint.Lib.N76_1Fin IGBlueprint.Lib.N76_1FreeTransferArea
namespace CriticalFK.P05

lemma jj_eq_incCov (z w : ℂ) (r R : ℝ) {s S : ℝ} (hs : 0 < s) (hS : 0 < S) :
    jj z r R w s S = incCov z r z R w s w S := by
  have he : concPot w s S = fun v => circLog w S v - circLog w s v := by
    funext v
    rw [circLog_eq_log_max hs, circLog_eq_log_max hS]
    rfl
  unfold jj
  rw [CoordReg.integral_circleUnif_eq_circleAverage (continuous_concPot w hs hS).measurable,
    CoordReg.integral_circleUnif_eq_circleAverage (continuous_concPot w hs hS).measurable, he]
  rw [Real.circleAverage_fun_sub
      (continuous_circLog hS.ne' w).continuousOn.circleIntegrable'
      (continuous_circLog hs.ne' w).continuousOn.circleIntegrable',
    Real.circleAverage_fun_sub
      (continuous_circLog hS.ne' w).continuousOn.circleIntegrable'
      (continuous_circLog hs.ne' w).continuousOn.circleIntegrable']
  unfold incCov circCov
  ring

/-- Exact comparison of concentric-increment processes, with no boundary error. -/
theorem dirichlet_increment_law {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {h : Ω → DistC} {H : ℝ → ℂ → Ω → ℝ}
    (hh : IsWholePlaneGFF h P) (hH : IsCircleAvgVersion h P H)
    (hm : ∀ r, 0 < r → ∀ z, Measurable (H r z))
    {U : Window} (hadm : ZBAdmissible U)
    (hraw : ∀ᵐ g ∂gffLaw U 0, RawGood g)
    {T : Type} (x : T → ℂ) (s S : T → ℝ)
    (hs : ∀ t, 0 < s t) (hsS : ∀ t, s t ≤ S t)
    (hx : ∀ t, closedBall (x t) (S t) ⊆ points U) :
    (gffLaw U 0).map (fun g t => quantumCircle g (x t) (s t) - quantumCircle g (x t) (S t)) =
      P.map (fun ω t => H (s t) (x t) ω - H (S t) (x t) ω) := by
  have := hh.gaussian.isProbabilityMeasure
  have := IGBlueprint.Lib.N25_2.isProbabilityMeasure_gffLaw hadm locallyIntegrableOn_zero
  obtain ⟨hBm, hBG, hB0, hBcov⟩ := dir_law hadm hraw hs hsS hx
  have hS : ∀ t, 0 < S t := fun t => (hs t).trans_le (hsS t)
  apply IGBlueprint.Lib.N76_1ProcessLaw.path_law_eq hBG
    (hH.isGaussianProcess hh (fun t => ((⟨s t, hs t⟩, x t), (⟨S t, hS t⟩, x t))))
    hBm (fun t => (hm _ (hs t) _).sub (hm _ (hS t) _)) hB0
    (fun t => hH.integral_sub hh (hs t) (hS t) _ _)
  intro t t'
  rw [hBcov, covariance_comm,
    covariance_congr_ae (hH.sub_ae_eq (hs t') (hS t') _ _)
      (hH.sub_ae_eq (hs t) (hS t) _ _),
    covariance_cInc hh (hs t') (hS t') (hs t) (hS t)]
  exact jj_eq_incCov _ _ _ _ (hs t) (hS t)

end CriticalFK.P05
