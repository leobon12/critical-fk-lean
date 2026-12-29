import CriticalFK.P202Disk
import IGBlueprint.Lib.N30_2AmbientCov

/-! Uniform regularity for a centered Gaussian field whose test variances
are dominated by a Dirichlet covariance. This includes zero extensions
from an inserted subdomain, and tests crossing the inserted trace. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint Metric LQGMetric
open scoped ENNReal NNReal

namespace CriticalFK.P207
open S10 P202 InteractingSLE.Sobolev

theorem gaussian_moment_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {U : Window} {h : Ω → Fld U}
    (hmh : Measurable h)
    (hg : ∀ φ : Test U, HasGaussianLaw (fun ω => h ω φ) P)
    (hc : ∀ φ : Test U, (∫ ω, h ω φ ∂P) = 0)
    (hcov : ∀ φ : Test U, Var[fun ω => h ω φ; P] ≤ greenCov (points U) φ φ) (φ : Test U) {s p : ℝ} (hs : 0 ≤ s) (hp : 0 < p)
    (hv : greenCov (points U) φ φ ≤ s ^ 2) :
    ∫⁻ ω, ENNReal.ofReal |h ω φ| ^ p ∂P ≤ gaussMoment p * ENNReal.ofReal s ^ p := by
  have hm : Measurable fun ω => h ω φ := (LQGMetric.measurable_distOn_apply φ).comp hmh
  set v := Var[fun ω => h ω φ; P] with hvd
  have hv0 : 0 ≤ v := variance_nonneg _ _
  have hmap : P.map (fun ω => h ω φ) = (gaussianReal 0 1).map (fun x => Real.sqrt v * x) := by
    rw [(hg φ).map_eq_gaussianReal, hc φ, gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    apply NNReal.eq
    show max v 0 = Real.sqrt v ^ 2
    rw [Real.sq_sqrt hv0, max_eq_left hv0]
  have hf : Measurable fun x : ℝ => ENNReal.ofReal |x| ^ p :=
    (ENNReal.measurable_ofReal.comp measurable_id.abs).pow_const p
  have e1 : ∫⁻ ω, ENNReal.ofReal |h ω φ| ^ p ∂P = ∫⁻ x, ENNReal.ofReal |x| ^ p ∂P.map (fun ω => h ω φ) :=
    (lintegral_map hf hm).symm
  rw [e1, hmap, lintegral_map hf (measurable_const_mul _)]
  have hsv : Real.sqrt v ≤ s := Real.sqrt_le_iff.2 ⟨hs, (hcov φ).trans hv⟩
  have h3 : ∀ x : ℝ, ENNReal.ofReal |Real.sqrt v * x| ^ p ≤ ENNReal.ofReal s ^ p * ENNReal.ofReal |x| ^ p := fun x => by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.ofReal_mul hs]
    refine ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) hp.le
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_right hsv (abs_nonneg _)
  refine (lintegral_mono h3).trans (le_of_eq ?_)
  rw [lintegral_const_mul _ hf, mul_comm, gaussMoment]

variable {U : Window}

theorem gaussian_mean_avg_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Fld U}
    (hmh : Measurable h)
    (hg : ∀ φ : Test U, HasGaussianLaw (fun ω => h ω φ) P)
    (hc : ∀ φ : Test U, (∫ ω, h ω φ ∂P) = 0)
    (hcov : ∀ φ : Test U, Var[fun ω => h ω φ; P] ≤ greenCov (points U) φ φ) {ρ p s : ℝ} (hρ : 0 < ρ) (hp : 0 < p) (hs : 0 ≤ s) (θ : Test U)
    (hv : ∀ t : ℂ → ℝ, (∀ x, |t x| ≤ 1) → ∀ φ : Test U, (∀ x, φ x = θ x * t x) → greenCov (points U) φ φ ≤ s ^ 2) :
    ∫⁻ ω, avg ρ p θ (h ω) ∂P ≤ wm 1 univ * (2 * gaussMoment p) * ENNReal.ofReal s ^ p := by
  have hj := measurable_avg_joint hmh p θ
  unfold avg
  rw [lintegral_lintegral_swap hj.aemeasurable]
  have h1 : ∀ ξ, ∫⁻ ω, (ENNReal.ofReal |h ω (cosTest θ ξ)| ^ p + ENNReal.ofReal |h ω (sinTest θ ξ)| ^ p) ∂P ≤
      2 * gaussMoment p * ENNReal.ofReal s ^ p := fun ξ => by
    have hm : Measurable fun ω => ENNReal.ofReal |h ω (cosTest θ ξ)| ^ p :=
      (ENNReal.measurable_ofReal.comp ((LQGMetric.measurable_distOn_apply (cosTest θ ξ)).comp hmh).abs).pow_const p
    rw [lintegral_add_left hm]
    have a1 := gaussian_moment_le hmh hg hc hcov (cosTest θ ξ) hs hp (hv _ (fun x => Real.abs_cos_le_one _) _ fun x => cosTest_apply θ ξ x)
    have a2 := gaussian_moment_le hmh hg hc hcov (sinTest θ ξ) hs hp (hv _ (fun x => Real.abs_sin_le_one _) _ fun x => sinTest_apply θ ξ x)
    refine (add_le_add a1 a2).trans (le_of_eq ?_)
    ring
  refine (lintegral_mono h1).trans (le_of_eq ?_)
  rw [lintegral_const, wm_univ hρ]
  ring

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {h : Ω → Fld U}

theorem gaussian_mean_lim_le (hmh : Measurable h)
    (hg : ∀ φ : Test U, HasGaussianLaw (fun ω => h ω φ) P)
    (hc : ∀ φ : Test U, (∫ ω, h ω φ ∂P) = 0)
    (hcov : ∀ φ : Test U, Var[fun ω => h ω φ; P] ≤ greenCov (points U) φ φ) {p s ρ : ℝ} (hρ : 0 < ρ) (hp : 0 < p) (hs : 0 ≤ s) (g : ℂ)
    (hv : ∀ φ : Test U, (∀ x, |φ x| ≤ 1) → (∀ x ∉ closedBall g (4 * ρ), φ x = 0) → greenCov (points U) φ φ ≤ s ^ 2) :
    ∫⁻ ω, lim U p g ρ (h ω) ∂P ≤ wm 1 univ * (2 * gaussMoment p) * ENNReal.ofReal s ^ p := by
  have h1 : ∀ m, ∫⁻ ω, avg ρ p (theta U g ρ m) (h ω) ∂P ≤ wm 1 univ * (2 * gaussMoment p) * ENNReal.ofReal s ^ p := by
    intro m
    refine gaussian_mean_avg_le hmh hg hc hcov hρ hp hs _ fun t ht φ hφ => hv φ (fun x => ?_) (fun x hx => ?_)
    · rw [hφ, abs_mul]
      calc |theta U g ρ m x| * |t x| ≤ 1 * 1 := mul_le_mul (abs_theta U g ρ m x) (ht x) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    · rw [mem_closedBall, not_le] at hx
      rw [hφ, theta_apply, cutAt_zero hρ hx.le, mul_zero, zero_mul]
  refine (lintegral_liminf_le fun m => (measurable_avg ρ p (theta U g ρ m)).comp hmh).trans ?_
  exact (liminf_le_liminf (Eventually.of_forall h1)).trans (le_of_eq (liminf_const _))

end CriticalFK.P207
