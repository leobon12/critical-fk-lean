import MoT.S03S2D
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Distributions.Gaussian.Real

/-! P129. A series of independent standard Gaussians with summable coefficients: characteristic
function, and exponential moments of the sum of the absolute values. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal
namespace CriticalFK.P129

variable {ι : Type}

/-- Independent standard Gaussians. -/
def noise (ι : Type) : Measure (ι → ℝ) := Measure.infinitePi fun _ => gaussianReal 0 1

instance : IsProbabilityMeasure (noise ι) := by unfold noise; infer_instance

theorem noise_eval (i : ι) : (noise ι).map (fun x => x i) = gaussianReal 0 1 :=
  Measure.infinitePi_map_eval (fun _ : ι => gaussianReal 0 1) i

/-- The absolute sum. -/
def tot (a : ι → ℝ) (x : ι → ℝ) : ℝ := ∑' i, a i * |x i|

theorem lint_eval (i : ι) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f (x i) ∂noise ι = ∫⁻ t, f t ∂gaussianReal 0 1 := by
  rw [← noise_eval i, lintegral_map hf (measurable_pi_apply i)]

theorem lint_exp_abs (c : ℝ) :
    ∫⁻ t, ENNReal.ofReal (Real.exp (c * |t|)) ∂gaussianReal 0 1 ≠ ⊤ := by
  have h : Integrable (fun t : ℝ => Real.exp (c * |t|)) (gaussianReal 0 1) :=
    integrable_exp_mul_abs (X := fun t => t) (integrable_exp_mul_gaussianReal c)
      (by simpa using integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-c))
  exact (ofReal_integral_eq_lintegral_ofReal h (ae_of_all _ fun t => (Real.exp_pos _).le)) ▸
    ENNReal.ofReal_ne_top

/-- Almost surely the absolute sum converges. -/
theorem ae_summable [Countable ι] {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hs : Summable a) :
    ∀ᵐ x ∂noise ι, Summable fun i => a i * |x i| := by
  have h1 : ∫⁻ x, ∑' i, ENNReal.ofReal (a i * |x i|) ∂noise ι ≠ ⊤ := by
    rw [lintegral_tsum fun i => (by fun_prop : Measurable fun x : ι → ℝ =>
      ENNReal.ofReal (a i * |x i|)).aemeasurable]
    have e : ∀ i, ∫⁻ x, ENNReal.ofReal (a i * |x i|) ∂noise ι =
        ENNReal.ofReal (a i) * ∫⁻ t, ENNReal.ofReal |t| ∂gaussianReal 0 1 := fun i => by
      rw [lint_eval i (f := fun t => ENNReal.ofReal (a i * |t|)) (by fun_prop),
        ← lintegral_const_mul _ (by fun_prop)]
      simp only [ENNReal.ofReal_mul (ha i)]
    simp only [e]
    rw [ENNReal.tsum_mul_right]
    refine ENNReal.mul_ne_top hs.tsum_ofReal_ne_top (ne_top_of_le_ne_top (lint_exp_abs 1) ?_)
    exact lintegral_mono fun t => ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp (1 * |t|)])
  filter_upwards [ae_lt_top (by fun_prop) h1] with x hx
  have := ENNReal.summable_toReal hx.ne
  exact this.congr fun i => ENNReal.toReal_ofReal (mul_nonneg (ha i) (abs_nonneg _))

/-- Convexity of the exponential, for a countable convex combination. -/
theorem exp_tsum_le {p y : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hp1 : HasSum p 1)
    (hy : Summable fun i => p i * y i) :
    ENNReal.ofReal (Real.exp (∑' i, p i * y i)) ≤ ∑' i, ENNReal.ofReal (p i * Real.exp (y i)) := by
  by_cases h : ∑' i, ENNReal.ofReal (p i * Real.exp (y i)) = ⊤
  · rw [h]; exact le_top
  have h0 : ∀ i, 0 ≤ p i * Real.exp (y i) := fun i => mul_nonneg (hp i) (Real.exp_pos _).le
  have hs : Summable fun i => p i * Real.exp (y i) :=
    (ENNReal.summable_toReal h).congr fun i => ENNReal.toReal_ofReal (h0 i)
  rw [← ENNReal.ofReal_tsum_of_nonneg h0 hs]
  refine ENNReal.ofReal_le_ofReal ?_
  set m := ∑' i, p i * y i with hm
  have e : HasSum (fun i => Real.exp m * (p i * y i + p i * (1 - m))) (Real.exp m * (m + 1 * (1 - m))) :=
    (hy.hasSum.add (hp1.mul_right (1 - m))).mul_left _
  have e1 : Real.exp m * (m + 1 * (1 - m)) = Real.exp m := by ring
  rw [e1] at e
  refine e.tsum_eq ▸ Summable.tsum_le_tsum (fun i => ?_) e.summable hs
  have h1 := Real.add_one_le_exp (y i - m)
  have h2 : Real.exp (y i) = Real.exp m * Real.exp (y i - m) := by rw [← Real.exp_add]; congr 1; ring
  rw [h2]
  have h3 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (hp i) (Real.exp_pos m).le)
  nlinarith

/-- All exponential moments of the absolute sum. -/
theorem lint_exp_tot [Countable ι] {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hs : Summable a) (c : ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (c * tot a x)) ∂noise ι ≠ ⊤ := by
  rcases (tsum_nonneg ha).eq_or_lt with h0 | hA
  · have h1 : ∀ i, a i = 0 := fun i => le_antisymm (h0 ▸ hs.le_tsum i fun j _ => ha j) (ha i)
    simp [tot, h1]
  set A := ∑' i, a i with hAd
  have hp1 : HasSum (fun i => a i / A) 1 := by
    have := hs.hasSum.div_const A
    rwa [← hAd, div_self hA.ne'] at this
  refine ne_top_of_le_ne_top (lint_exp_abs (c * A)) ?_
  calc ∫⁻ x, ENNReal.ofReal (Real.exp (c * tot a x)) ∂noise ι
      ≤ ∫⁻ x, ∑' i, ENNReal.ofReal (a i / A * Real.exp (c * A * |x i|)) ∂noise ι := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_summable ha hs] with x hx
        have e : ∀ i, a i / A * (c * A * |x i|) = c * (a i * |x i|) := fun i => by field_simp
        have h2 := exp_tsum_le (y := fun i => c * A * |x i|) (fun i => div_nonneg (ha i) hA.le) hp1
          ((hx.mul_left c).congr fun i => (e i).symm)
        simp only [e, tsum_mul_left] at h2
        exact h2
    _ = ∑' i, ENNReal.ofReal (a i / A) *
          ∫⁻ t, ENNReal.ofReal (Real.exp (c * A * |t|)) ∂gaussianReal 0 1 := by
        rw [lintegral_tsum fun i => (by fun_prop : Measurable fun x : ι → ℝ =>
          ENNReal.ofReal (a i / A * Real.exp (c * A * |x i|))).aemeasurable]
        refine tsum_congr fun i => ?_
        rw [lint_eval i (f := fun t => ENNReal.ofReal (a i / A * Real.exp (c * A * |t|))) (by fun_prop),
          ← lintegral_const_mul _ (by fun_prop)]
        simp only [ENNReal.ofReal_mul (div_nonneg (ha i) hA.le)]
    _ = _ := by
        rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg
          (fun i => div_nonneg (ha i) hA.le) hp1.summable, hp1.tsum_eq, ENNReal.ofReal_one, one_mul]

theorem cis_sum (s : Finset ι) (f : ι → ℝ) : cis (∑ i ∈ s, f i) = ∏ i ∈ s, cis (f i) := by
  simp only [cis]
  rw [← Complex.exp_sum, ← Finset.sum_mul]
  push_cast; rfl

theorem int_cis_eval (i : ι) (b : ℝ) : ∫ x, cis (b * x i) ∂noise ι = Complex.exp (-(b ^ 2 : ℝ) / 2) := by
  have h : ∫ x, cis (b * x i) ∂noise ι = ∫ t, cis (b * t) ∂gaussianReal 0 1 := by
    rw [← noise_eval i, integral_map (measurable_pi_apply i).aemeasurable]
    exact (S03F1.continuous_cis.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  have h2 := charFun_gaussianReal (μ := 0) (v := 1) b
  rw [charFun_apply_real] at h2
  rw [h]
  refine Eq.trans ?_ (h2.trans ?_)
  · refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [cis]; push_cast; rfl
  · congr 1; push_cast; ring

/-- The characteristic function of the sum of the series. -/
theorem char_series [Countable ι] {b : ι → ℝ} (hb : Summable fun i => |b i|) :
    ∫ x, cis (∑' i, b i * x i) ∂noise ι = charGaussian 0 (∑' i, b i ^ 2) := by
  have h1 : ∀ s : Finset ι, ∫ x, cis (∑ i ∈ s, b i * x i) ∂noise ι =
      Complex.exp (-(∑ i ∈ s, b i ^ 2 : ℝ) / 2) := fun s => by
    have hi : iIndepFun (fun (i : ι) (x : ι → ℝ) => cis (b i * x i)) (noise ι) :=
      iIndepFun_infinitePi (P := fun _ : ι => gaussianReal 0 1) (X := fun i t => cis (b i * t))
        fun i => (S03F1.continuous_cis.comp (continuous_const.mul continuous_id)).measurable
    have hi' := hi.precomp (Subtype.val_injective (p := fun i => i ∈ s))
    have h2 := hi'.integral_fun_prod_eq_prod_integral fun i =>
      ((S03F1.continuous_cis.comp (continuous_const.mul (continuous_apply i.1))).measurable).aestronglyMeasurable
    simp only [cis_sum]
    refine Eq.trans ?_ (h2.trans ?_)
    · refine integral_congr_ae (ae_of_all _ fun x => ?_)
      exact (Finset.prod_coe_sort s fun i => cis (b i * x i)).symm
    · refine (Finset.prod_coe_sort s fun i => ∫ x, cis (b i * x i) ∂noise ι).trans ?_
      simp only [int_cis_eval]
      rw [← Complex.exp_sum]
      congr 1
      push_cast
      rw [← Finset.sum_div, Finset.sum_neg_distrib]
  have hsq : Summable fun i => b i ^ 2 := by
    obtain ⟨M, hM⟩ := hb.tendsto_cofinite_zero.bddAbove_range_of_cofinite
    refine Summable.of_nonneg_of_le (fun i => sq_nonneg _) (fun i => ?_) (hb.mul_left M)
    rw [← sq_abs, sq]
    exact mul_le_mul_of_nonneg_right (hM ⟨i, rfl⟩) (abs_nonneg _)
  have h3 : Tendsto (fun s : Finset ι => ∫ x, cis (∑ i ∈ s, b i * x i) ∂noise ι) atTop
      (𝓝 (∫ x, cis (∑' i, b i * x i) ∂noise ι)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
      (Eventually.of_forall fun s => ?_) (Eventually.of_forall fun s => ae_of_all _ fun x => ?_)
      (integrable_const _) ?_
    · exact (S03F1.continuous_cis.comp (by fun_prop)).measurable.aestronglyMeasurable
    · exact (S03F1.norm_cis _).le
    · filter_upwards [ae_summable (fun i => abs_nonneg (b i)) hb] with x hx
      have : Summable fun i => b i * x i := by
        refine Summable.of_norm (hx.congr fun i => ?_)
        rw [Real.norm_eq_abs, abs_mul]
      exact (S03F1.continuous_cis.tendsto _).comp this.hasSum
  refine tendsto_nhds_unique h3 ?_
  simp only [h1, charGaussian]
  have h4 : Tendsto (fun s : Finset ι => ∑ i ∈ s, b i ^ 2) atTop (𝓝 (∑' i, b i ^ 2)) := hsq.hasSum
  have h5 : Continuous fun u : ℝ => Complex.exp (-(u : ℂ) / 2) := by fun_prop
  refine ((h5.tendsto _).comp h4).congr' (Eventually.of_forall fun s => rfl) |>.trans (le_of_eq ?_)
  congr 2
  push_cast; ring

end CriticalFK.P129
