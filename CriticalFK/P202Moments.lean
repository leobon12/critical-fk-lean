import CriticalFK.P202Fourier
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-! P202: moments of the averages of the free field over localized trigonometric functions. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint Metric LQGMetric
open scoped ENNReal NNReal RealInnerProductSpace

namespace CriticalFK.P202
open S10 InteractingSLE.Sobolev

/-- The absolute moment of a standard Gaussian. -/
def gaussMoment (p : ℝ) : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal |x| ^ p ∂gaussianReal 0 1

theorem gaussMoment_ne_top {p : ℝ} (hp : 0 < p) : gaussMoment p ≠ ⊤ := by
  have h : MemLp id (ENNReal.ofReal p) (gaussianReal 0 1) := by
    have := memLp_id_gaussianReal (μ := 0) (v := 1) (⟨p, hp.le⟩ : ℝ≥0)
    convert this using 1
    exact ENNReal.ofReal_eq_coe_nnreal hp.le
  have h2 := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top h.2
  rw [ENNReal.toReal_ofReal hp.le] at h2
  refine ne_of_lt (lt_of_le_of_lt (le_of_eq ?_) h2)
  refine lintegral_congr fun x => ?_
  rw [id, Real.enorm_eq_ofReal_abs]

theorem moment_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {U : Window} {h : Ω → Fld U}
    (hh : IsZeroBoundaryGFF U h P) (φ : Test U) {s p : ℝ} (hs : 0 ≤ s) (hp : 0 < p)
    (hv : greenCov (points U) φ φ ≤ s ^ 2) :
    ∫⁻ ω, ENNReal.ofReal |h ω φ| ^ p ∂P ≤ gaussMoment p * ENNReal.ofReal s ^ p := by
  have hm : Measurable fun ω => h ω φ := hh.process.measurable φ
  have hg : HasGaussianLaw (fun ω => h ω φ) P := hh.process.gaussian.hasGaussianLaw_eval φ
  have hc := hh.process.centered φ
  have hvar : Var[fun ω => h ω φ; P] = greenCov (points U) φ φ := by
    rw [← covariance_self hm.aemeasurable]; exact hh.process.covariance_eq φ φ
  set v := greenCov (points U) φ φ with hvd
  have hv0 : 0 ≤ v := by rw [← hvar]; exact variance_nonneg _ _
  have hmap : P.map (fun ω => h ω φ) = (gaussianReal 0 1).map (fun x => Real.sqrt v * x) := by
    rw [hg.map_eq_gaussianReal, hc, hvar, gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    apply NNReal.eq
    show max v 0 = Real.sqrt v ^ 2
    rw [Real.sq_sqrt hv0, max_eq_left hv0]
  have hf : Measurable fun x : ℝ => ENNReal.ofReal |x| ^ p :=
    (ENNReal.measurable_ofReal.comp measurable_id.abs).pow_const p
  have e1 : ∫⁻ ω, ENNReal.ofReal |h ω φ| ^ p ∂P = ∫⁻ x, ENNReal.ofReal |x| ^ p ∂P.map (fun ω => h ω φ) :=
    (lintegral_map hf hm).symm
  rw [e1, hmap, lintegral_map hf (measurable_const_mul _)]
  have hsv : Real.sqrt v ≤ s := Real.sqrt_le_iff.2 ⟨hs, hv⟩
  have h3 : ∀ x : ℝ, ENNReal.ofReal |Real.sqrt v * x| ^ p ≤ ENNReal.ofReal s ^ p * ENNReal.ofReal |x| ^ p := fun x => by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.ofReal_mul hs]
    refine ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) hp.le
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_right hsv (abs_nonneg _)
  refine (lintegral_mono h3).trans (le_of_eq ?_)
  rw [lintegral_const_mul _ hf, mul_comm, gaussMoment]

variable {U : Window}

theorem measurable_trig {f : ℂ → Test U} (hf : Continuous f) :
    Measurable fun q : ℂ × Fld U => q.2 (f q.1) :=
  measurable_uncurry_of_continuous_of_measurable (u := fun (ξ : ℂ) (T : Fld U) => T (f ξ))
    (fun T => T.continuous.comp hf) (fun ξ => LQGMetric.measurable_distOn_apply (f ξ))

theorem measurable_avg_integrand (p : ℝ) (θ : Test U) : Measurable fun q : ℂ × Fld U =>
    (ENNReal.ofReal |q.2 (cosTest θ q.1)| ^ p + ENNReal.ofReal |q.2 (sinTest θ q.1)| ^ p) :=
  ((ENNReal.measurable_ofReal.comp (measurable_trig (continuous_cosTest θ)).abs).pow_const p).add
    ((ENNReal.measurable_ofReal.comp (measurable_trig (continuous_sinTest θ)).abs).pow_const p)

instance {ρ : ℝ} : SFinite (wm ρ) := by unfold wm; infer_instance

theorem measurable_avg (ρ p : ℝ) (θ : Test U) : Measurable (avg ρ p θ) :=
  (measurable_avg_integrand p θ).lintegral_prod_left'

theorem measurable_avg_joint {Ω : Type} [MeasurableSpace Ω] {h : Ω → Fld U} (hh : Measurable h) (p : ℝ) (θ : Test U) :
    Measurable fun q : Ω × ℂ => ENNReal.ofReal |h q.1 (cosTest θ q.2)| ^ p +
      ENNReal.ofReal |h q.1 (sinTest θ q.2)| ^ p := by
  have hq : Measurable fun q : Ω × ℂ => ((q.2, h q.1) : ℂ × Fld U) := measurable_snd.prodMk (hh.comp measurable_fst)
  have h1 := measurable_avg_integrand p θ
  generalize hg : (fun q : ℂ × Fld U =>
    (ENNReal.ofReal |q.2 (cosTest θ q.1)| ^ p + ENNReal.ofReal |q.2 (sinTest θ q.1)| ^ p)) = g at h1
  have e : (fun q : Ω × ℂ => ENNReal.ofReal |h q.1 (cosTest θ q.2)| ^ p + ENNReal.ofReal |h q.1 (sinTest θ q.2)| ^ p) =
      fun q => g (q.2, h q.1) := by rw [← hg]
  rw [e]
  exact h1.comp hq

/-- **The mean of an average.** -/
theorem mean_avg_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Fld U}
    (hh : IsZeroBoundaryGFF U h P) {ρ p s : ℝ} (hρ : 0 < ρ) (hp : 0 < p) (hs : 0 ≤ s) (θ : Test U)
    (hv : ∀ t : ℂ → ℝ, (∀ x, |t x| ≤ 1) → ∀ φ : Test U, (∀ x, φ x = θ x * t x) → greenCov (points U) φ φ ≤ s ^ 2) :
    ∫⁻ ω, avg ρ p θ (h ω) ∂P ≤ wm 1 univ * (2 * gaussMoment p) * ENNReal.ofReal s ^ p := by
  have hj := measurable_avg_joint hh.measurable p θ
  unfold avg
  rw [lintegral_lintegral_swap hj.aemeasurable]
  have h1 : ∀ ξ, ∫⁻ ω, (ENNReal.ofReal |h ω (cosTest θ ξ)| ^ p + ENNReal.ofReal |h ω (sinTest θ ξ)| ^ p) ∂P ≤
      2 * gaussMoment p * ENNReal.ofReal s ^ p := fun ξ => by
    have hm : Measurable fun ω => ENNReal.ofReal |h ω (cosTest θ ξ)| ^ p :=
      (ENNReal.measurable_ofReal.comp (hh.process.measurable (cosTest θ ξ)).abs).pow_const p
    rw [lintegral_add_left hm]
    have a1 := moment_le hh (cosTest θ ξ) hs hp (hv _ (fun x => Real.abs_cos_le_one _) _ fun x => cosTest_apply θ ξ x)
    have a2 := moment_le hh (sinTest θ ξ) hs hp (hv _ (fun x => Real.abs_sin_le_one _) _ fun x => sinTest_apply θ ξ x)
    refine (add_le_add a1 a2).trans (le_of_eq ?_)
    ring
  refine (lintegral_mono h1).trans (le_of_eq ?_)
  rw [lintegral_const, wm_univ hρ]
  ring

end CriticalFK.P202
