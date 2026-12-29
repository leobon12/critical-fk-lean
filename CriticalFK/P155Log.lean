import LQGMetric.Papers.CONF.S3D127D1
import IGBlueprint.Lib.N37_3Carry
import MoT.S06O2A
import MoT.S03F1D

/-! P155, part 2: the truncated logarithm. Convolution with it inverts the Laplacian up to a smooth kernel. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT Laplacian Convolution
open scoped NNReal ENNReal Real ContDiff
namespace CriticalFK.P155

variable {δ : ℝ} (hδ : 0 < δ)

/-- The cutoff at scale `δ`. -/
def cth : ContDiffBump (0 : ℂ) := ⟨δ / 2, δ, by positivity, by linarith⟩

def tlog (t : ℂ) : ℝ := -(2 * π)⁻¹ * (cth hδ t * Real.log ‖t‖)
def rlog (t : ℂ) : ℝ := (1 - cth hδ t) * Real.log ‖t‖
def eta (t : ℂ) : ℝ := (2 * π)⁻¹ * Δ (rlog hδ) t

theorem rlog_smooth : ContDiff ℝ ∞ (rlog hδ) := by
  refine contDiff_iff_contDiffAt.2 fun t => ?_
  by_cases ht : t = 0
  · subst ht
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) (half_pos hδ)] with z hz
    have h1 : cth hδ z = 1 := (cth hδ).one_of_mem_closedBall hz
    simp [rlog, h1]
  · exact (contDiffAt_const.sub (cth hδ).contDiffAt).mul ((contDiffAt_norm ℝ ht).log (norm_ne_zero_iff.2 ht))

theorem lap_smooth {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (Δ f) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  have h : ContDiff ℝ ∞ (iteratedFDeriv ℝ 2 f) := hf.iteratedFDeriv_right (m := ∞) (by norm_cast)
  have h2 : ∀ v : Fin 2 → ℂ, ContDiff ℝ ∞ fun x => iteratedFDeriv ℝ 2 f x v := fun v =>
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => ℂ) ℝ v).contDiff.comp h
  exact (h2 _).add (h2 _)

theorem eta_smooth : ContDiff ℝ ∞ (eta hδ) := contDiff_const.mul (lap_smooth (rlog_smooth hδ))

theorem eta_zero {t : ℂ} (ht : δ < ‖t‖) : eta hδ t = 0 := by
  have h0 : t ≠ 0 := fun h => by rw [h, norm_zero] at ht; linarith
  have h1 : rlog hδ =ᶠ[𝓝 t] fun z => Real.log ‖z‖ := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds ht] with z hz
    have h2 : cth hδ z = 0 := (cth hδ).zero_of_le_dist (by rw [dist_zero_right]; exact (le_of_lt hz))
    simp [rlog, h2]
  have h3 : Δ (rlog hδ) t = Δ (fun z : ℂ => Real.log ‖z‖) t := (InnerProductSpace.laplacian_congr_nhds h1).eq_of_nhds
  unfold eta
  have h4 : Δ (fun z : ℂ => Real.log ‖z‖) t = 0 := (AnalyticAt.harmonicAt_log_norm (f := fun z : ℂ => z) analyticAt_id h0).2.eq_of_nhds
  rw [h3, h4, mul_zero]

theorem tlog_int : Integrable (tlog hδ) := by
  have h1 := QuantumZipper.K3.locallyIntegrable_log_norm
  have h2 : IntegrableOn (fun t : ℂ => Real.log ‖t‖) (Metric.closedBall 0 δ) := h1.integrableOn_isCompact (isCompact_closedBall _ _)
  have h3 : Integrable ((Metric.closedBall (0 : ℂ) δ).indicator fun t : ℂ => Real.log ‖t‖) :=
    (integrable_indicator_iff measurableSet_closedBall).2 h2
  have h4 : Integrable fun t => cth hδ t * (Metric.closedBall (0 : ℂ) δ).indicator (fun t : ℂ => Real.log ‖t‖) t :=
    h3.bdd_mul (c := 1) (cth hδ).continuous.aestronglyMeasurable (ae_of_all _ fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (cth hδ).nonneg]; exact (cth hδ).le_one)
  refine (h4.const_mul (-(2 * π)⁻¹)).congr (ae_of_all _ fun t => ?_)
  show -(2 * π)⁻¹ * _ = -(2 * π)⁻¹ * _
  congr 1
  by_cases ht : t ∈ Metric.closedBall (0 : ℂ) δ
  · rw [indicator_of_mem ht]
  · have : cth hδ t = 0 := (cth hδ).zero_of_le_dist (not_le.1 ht).le
    rw [this, zero_mul, zero_mul]

theorem tlog_zero {t : ℂ} (ht : δ ≤ ‖t‖) : tlog hδ t = 0 := by
  have : cth hδ t = 0 := (cth hδ).zero_of_le_dist (by rw [dist_zero_right]; exact ht)
  rw [tlog, this, zero_mul, mul_zero]

theorem lap_shift {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (x t : ℂ) : Δ (fun t => f (x - t)) t = Δ f (x - t) := by
  have h := Lib.N37_3Cy.laplacian_comp_holo_at (F := f) (m := fun t => x - t) isOpen_univ (hf.of_le (by norm_cast))
    ((differentiable_id.const_sub x).differentiableOn) (mem_univ t)
  have h2 : deriv (fun t : ℂ => x - t) t = -1 := ((hasDerivAt_id t).const_sub x).deriv
  rw [h2] at h
  simpa using h

theorem lap_point {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (x : ℂ) :
    ∫ t, tlog hδ t * Δ φ (x - t) = -φ x + ∫ t, eta hδ t * φ (x - t) := by
  have s1 : ContDiff ℝ ∞ fun t => φ (x - t) := hφ.comp (contDiff_const.sub contDiff_id)
  have c1 : HasCompactSupport fun t => φ (x - t) := hc.comp_homeomorph (Homeomorph.subLeft x)
  have h1 := QuantumZipper.K3.integral_log_norm_sub_mul_laplacian (s1.of_le (by norm_cast)) c1 0
  have h2 := LQGMetric.CONF.ZBM.integral_mul_laplacian_comm ((rlog_smooth hδ).of_le (by norm_cast)) (s1.of_le (by norm_cast)) c1
  simp only [sub_zero, lap_shift hφ] at h1 h2
  have d1 : Continuous fun t => Δ φ (x - t) := (lap_smooth hφ).continuous.comp (by fun_prop)
  have d2 : HasCompactSupport fun t => Δ φ (x - t) :=
    (QuantumZipper.K3.hasCompactSupport_laplacian_K3 hc).comp_homeomorph (Homeomorph.subLeft x)
  have i1 : Integrable fun t => Real.log ‖t‖ * Δ φ (x - t) := by
    have := QuantumZipper.K3.integrable_log_norm_sub_mul_K3 d1 d2 0
    simpa only [sub_zero] using this
  have i2 : Integrable fun t => rlog hδ t * Δ φ (x - t) :=
    ((rlog_smooth hδ).continuous.mul d1).integrable_of_hasCompactSupport d2.mul_left
  have e1 : ∫ t, tlog hδ t * Δ φ (x - t) = -(2 * π)⁻¹ * (∫ t, Real.log ‖t‖ * Δ φ (x - t)) + (2 * π)⁻¹ * ∫ t, rlog hδ t * Δ φ (x - t) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (i1.const_mul _) (i2.const_mul _)]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [tlog, rlog]; ring
  have e2 : ∫ t, eta hδ t * φ (x - t) = (2 * π)⁻¹ * ∫ t, φ (x - t) * Δ (rlog hδ) t := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [eta]; ring
  rw [e1, e2, h1, h2]
  field_simp
end CriticalFK.P155
