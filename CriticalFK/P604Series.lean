import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.IntegrableExpMul
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Probability.Independence.Integration

/-! P604, series with independent standard Gaussian coefficients. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
namespace CriticalFK.P604

variable {ι : Type} [Countable ι]

/-- Independent standard Gaussian variables. -/
def gaussSeq (ι : Type) : Measure (ι → ℝ) := Measure.infinitePi fun _ => gaussianReal 0 1

instance : IsProbabilityMeasure (gaussSeq ι) := by unfold gaussSeq; infer_instance

omit [Countable ι] in
theorem coord_mp (i : ι) : MeasurePreserving (fun ξ : ι → ℝ => ξ i) (gaussSeq ι) (gaussianReal 0 1) :=
  measurePreserving_eval_infinitePi (fun _ => gaussianReal 0 1) i

theorem exp_abs_gauss (c : ℝ) : ∫⁻ x, ENNReal.ofReal (Real.exp (c * |x|)) ∂gaussianReal 0 1 < ⊤ := by
  have h := integrable_exp_mul_abs (X := fun x : ℝ => x) (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) c)
    (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-c))
  rw [← ofReal_integral_eq_lintegral_ofReal h (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  exact ENNReal.ofReal_lt_top

/-- All exponential moments of `Σ |ξ_i| b_i`. -/
theorem series_exp {b : ι → ℝ} (hb : ∀ i, 0 ≤ b i) (hs : Summable b) {c : ℝ} (hc : 0 ≤ c) :
    ∫⁻ ξ, ⨆ s : Finset ι, ENNReal.ofReal (Real.exp (c * ∑ i ∈ s, |ξ i| * b i)) ∂gaussSeq ι ≤
      1 + ∫⁻ x, ENNReal.ofReal (Real.exp (c * (∑' i, b i) * |x|)) ∂gaussianReal 0 1 := by
  set K := ∫⁻ x, ENNReal.ofReal (Real.exp (c * (∑' i, b i) * |x|)) ∂gaussianReal 0 1
  have hm : ∀ s : Finset ι, Measurable fun ξ : ι → ℝ => ENNReal.ofReal (Real.exp (c * ∑ i ∈ s, |ξ i| * b i)) := fun s => by fun_prop
  have hmono : ∀ ξ : ι → ℝ, Monotone fun s : Finset ι => ENNReal.ofReal (Real.exp (c * ∑ i ∈ s, |ξ i| * b i)) := fun ξ s t hst =>
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg hst fun i _ _ => mul_nonneg (abs_nonneg _) (hb i)) hc))
  rw [lintegral_iSup_directed (fun s => (hm s).aemeasurable) (directed_of_isDirected_le fun s t hst ξ => hmono ξ hst)]
  refine iSup_le fun s => ?_
  set B := ∑ i ∈ s, b i with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun i _ => hb i
  rcases hB0.eq_or_lt with h0 | h0
  · have h1 : ∀ i ∈ s, b i = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hb i).1 h0.symm
    refine le_trans (le_of_eq ?_) (le_self_add)
    rw [show (fun ξ : ι → ℝ => ENNReal.ofReal (Real.exp (c * ∑ i ∈ s, |ξ i| * b i))) = fun _ => 1 from funext fun ξ => by
      rw [Finset.sum_eq_zero fun i hi => by rw [h1 i hi, mul_zero], mul_zero, Real.exp_zero, ENNReal.ofReal_one]]
    simp
  have hle : B ≤ ∑' i, b i := hs.sum_le_tsum s fun i _ => hb i
  have hp : ∀ ξ : ι → ℝ, ENNReal.ofReal (Real.exp (c * ∑ i ∈ s, |ξ i| * b i)) ≤
      ∑ i ∈ s, ENNReal.ofReal (b i / B) * ENNReal.ofReal (Real.exp (c * (∑' i, b i) * |ξ i|)) := fun ξ => by
    have h1 := convexOn_exp.map_sum_le (t := s) (w := fun i => b i / B) (p := fun i => c * B * |ξ i|)
      (fun i _ => div_nonneg (hb i) hB0) (by rw [← Finset.sum_div, div_self h0.ne']) fun _ _ => mem_univ _
    have e : ∑ i ∈ s, (b i / B) • (c * B * |ξ i|) = c * ∑ i ∈ s, |ξ i| * b i := by
      rw [Finset.mul_sum s (fun i => |ξ i| * b i) c]
      apply Finset.sum_congr rfl
      intro i _
      rw [smul_eq_mul]; field_simp
    rw [e] at h1
    refine (ENNReal.ofReal_le_ofReal h1).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg (f := fun i => (b i / B) • Real.exp (c * B * |ξ i|)) fun i _ => smul_nonneg (div_nonneg (hb i) hB0) (Real.exp_pos _).le]
    refine Finset.sum_le_sum (f := fun i => ENNReal.ofReal ((b i / B) • Real.exp (c * B * |ξ i|))) fun i _ => ?_
    rw [smul_eq_mul, ENNReal.ofReal_mul (div_nonneg (hb i) hB0)]
    gcongr
  refine (lintegral_mono hp).trans ?_
  have hm2 : ∀ i ∈ s, Measurable fun ξ : ι → ℝ => ENNReal.ofReal (b i / B) * ENNReal.ofReal (Real.exp (c * (∑' i, b i) * |ξ i|)) :=
    fun i _ => by fun_prop
  rw [lintegral_finsetSum _ hm2]
  have hK : ∀ i, ∫⁻ ξ, ENNReal.ofReal (Real.exp (c * (∑' i, b i) * |ξ i|)) ∂gaussSeq ι = K := fun i =>
    (coord_mp i).lintegral_comp (f := fun x => ENNReal.ofReal (Real.exp (c * (∑' i, b i) * |x|))) (by fun_prop)
  simp only [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hK]
  rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun i _ => div_nonneg (hb i) hB0, ← Finset.sum_div, div_self h0.ne',
    ENNReal.ofReal_one, one_mul]
  exact le_add_self

/-- `Σ |ξ_i| b_i` in `[0, ∞]`. -/
def absSum (b : ι → ℝ) (ξ : ι → ℝ) : ℝ≥0∞ := ∑' i, ENNReal.ofReal (|ξ i| * b i)

theorem measurable_absSum (b : ι → ℝ) : Measurable (absSum b) :=
  Measurable.tsum fun i => by fun_prop

theorem absSum_ne_top {b : ι → ℝ} (hb : ∀ i, 0 ≤ b i) (hs : Summable b) : ∀ᵐ ξ ∂gaussSeq ι, absSum b ξ ≠ ⊤ := by
  have h := series_exp hb hs zero_le_one
  have h1 : (∫⁻ ξ, ⨆ s : Finset ι, ENNReal.ofReal (Real.exp (1 * ∑ i ∈ s, |ξ i| * b i)) ∂gaussSeq ι) ≠ ⊤ :=
    (h.trans_lt (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, exp_abs_gauss _⟩)).ne
  have hm : Measurable fun ξ : ι → ℝ => ⨆ s : Finset ι, ENNReal.ofReal (Real.exp (1 * ∑ i ∈ s, |ξ i| * b i)) :=
    Measurable.iSup fun s => by fun_prop
  filter_upwards [ae_lt_top hm h1] with ξ h2
  refine ((ENNReal.tsum_eq_iSup_sum).trans_le (iSup_le fun s => ?_)).trans_lt h2 |>.ne
  refine le_trans ?_ (le_iSup (fun s : Finset ι => ENNReal.ofReal (Real.exp (1 * ∑ i ∈ s, |ξ i| * b i))) s)
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (abs_nonneg _) (hb i)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [one_mul]
  exact (by linarith [Real.add_one_le_exp (∑ i ∈ s, |ξ i| * b i)])

theorem absSum_exp {b : ι → ℝ} (hb : ∀ i, 0 ≤ b i) (hs : Summable b) {c : ℝ} (hc : 0 ≤ c) :
    ∫⁻ ξ, ENNReal.ofReal (Real.exp (c * (absSum b ξ).toReal)) ∂gaussSeq ι < ⊤ := by
  refine (lintegral_mono_ae ?_).trans_lt ((series_exp hb hs hc).trans_lt (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, exp_abs_gauss _⟩))
  filter_upwards [absSum_ne_top hb hs] with ξ h
  have h1 : Summable fun i => |ξ i| * b i := by
    have := ENNReal.summable_toReal h
    refine this.congr fun i => ENNReal.toReal_ofReal (mul_nonneg (abs_nonneg _) (hb i))
  have h2 : (absSum b ξ).toReal = ∑' i, |ξ i| * b i := by
    rw [absSum, ← ENNReal.ofReal_tsum_of_nonneg (fun i => mul_nonneg (abs_nonneg _) (hb i)) h1,
      ENNReal.toReal_ofReal (tsum_nonneg fun i => mul_nonneg (abs_nonneg _) (hb i))]
  rw [h2]
  have h3 : Tendsto (fun s : Finset ι => ENNReal.ofReal (Real.exp (c * ∑ i ∈ s, |ξ i| * b i))) atTop
      (𝓝 (ENNReal.ofReal (Real.exp (c * ∑' i, |ξ i| * b i)))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp (h1.hasSum.const_mul c))
  exact le_of_tendsto h3 (Eventually.of_forall fun s => le_iSup (fun s : Finset ι => ENNReal.ofReal (Real.exp (c * ∑ i ∈ s, |ξ i| * b i))) s)

/-- The characteristic function of `Σ ξ_i c_i`. -/
theorem series_char {c : ι → ℝ} (hc : Summable fun i => |c i|) :
    ∫ ξ, Complex.exp (((∑' i, ξ i * c i : ℝ) : ℂ) * Complex.I) ∂gaussSeq ι = Complex.exp (-((∑' i, c i ^ 2 : ℝ) : ℂ) / 2) := by
  have hs2 : Summable fun i => c i ^ 2 := by
    have h := hc.of_norm_bounded_eventually (g := fun i => |c i|) (f := fun i => c i ^ 2) ?_
    · exact h
    · have := hc.tendsto_cofinite_zero.eventually (ge_mem_nhds zero_lt_one)
      filter_upwards [this] with i hi
      rw [Real.norm_eq_abs, abs_pow, sq]
      exact mul_le_of_le_one_left (abs_nonneg _) hi
  have h1 : ∀ s : Finset ι, ∫ ξ, Complex.exp (((∑ i ∈ s, ξ i * c i : ℝ) : ℂ) * Complex.I) ∂gaussSeq ι =
      Complex.exp (-((∑ i ∈ s, c i ^ 2 : ℝ) : ℂ) / 2) := fun s => by
    have hi : iIndepFun (fun (i : s) (ξ : ι → ℝ) => ξ i) (gaussSeq ι) :=
      (iIndepFun_infinitePi (P := fun _ : ι => gaussianReal 0 1) (X := fun _ x => x) fun _ => measurable_id).precomp
        Subtype.val_injective
    have h := hi.integral_fun_prod_comp (f := fun (i : s) (x : ℝ) => Complex.exp (((x * c i : ℝ) : ℂ) * Complex.I))
      (fun i => (measurable_pi_apply _).aemeasurable) fun i => by
        have : Continuous fun x : ℝ => Complex.exp (((x * c i : ℝ) : ℂ) * Complex.I) := by fun_prop
        exact this.aestronglyMeasurable
    have e1 : ∀ ξ : ι → ℝ, Complex.exp (((∑ i ∈ s, ξ i * c i : ℝ) : ℂ) * Complex.I) =
        ∏ i : s, Complex.exp (((ξ i * c i : ℝ) : ℂ) * Complex.I) := fun ξ => by
      rw [← Complex.exp_sum, ← Finset.sum_mul, ← Finset.sum_coe_sort s]
      push_cast; rfl
    simp only [e1]
    rw [h]
    have e2 : ∀ i : s, ∫ ξ : ι → ℝ, Complex.exp (((ξ i * c i : ℝ) : ℂ) * Complex.I) ∂gaussSeq ι = Complex.exp (-((c i ^ 2 : ℝ) : ℂ) / 2) := fun i => by
      have hc' : Continuous fun x : ℝ => Complex.exp (((x * c i : ℝ) : ℂ) * Complex.I) := by fun_prop
      have h2 := integral_map (μ := gaussSeq ι) (coord_mp (i : ι)).measurable.aemeasurable (hc'.aestronglyMeasurable)
      rw [(coord_mp (i : ι)).map_eq] at h2
      rw [← h2]
      have h3 := charFun_gaussianReal (μ := 0) (v := 1) (c i)
      rw [charFun_apply_real] at h3
      calc _ = ∫ x : ℝ, Complex.exp ((c i : ℂ) * x * Complex.I) ∂gaussianReal 0 1 := by
            congr 1; funext x; congr 1; push_cast; ring
        _ = _ := by rw [h3]; congr 1; push_cast; ring
    simp only [e2]
    rw [← Complex.exp_sum, ← Finset.sum_div, Finset.sum_neg_distrib, ← Finset.sum_coe_sort s]
    push_cast; rfl
  have h2 : Tendsto (fun s : Finset ι => ∫ ξ, Complex.exp (((∑ i ∈ s, ξ i * c i : ℝ) : ℂ) * Complex.I) ∂gaussSeq ι) atTop
      (𝓝 (∫ ξ, Complex.exp (((∑' i, ξ i * c i : ℝ) : ℂ) * Complex.I) ∂gaussSeq ι)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1) (Eventually.of_forall fun s => ?_)
      (Eventually.of_forall fun s => ae_of_all _ fun ξ => ?_) (integrable_const _) ?_
    · have : Measurable fun ξ : ι → ℝ => ∑ i ∈ s, ξ i * c i := by fun_prop
      exact (Complex.continuous_exp.measurable.comp ((Complex.measurable_ofReal.comp this).mul_const _)).aestronglyMeasurable
    · rw [Complex.norm_exp_ofReal_mul_I]
    · filter_upwards [absSum_ne_top (fun i => abs_nonneg (c i)) hc] with ξ hξ
      have h1 : Summable fun i => ξ i * c i := by
        have := ENNReal.summable_toReal hξ
        refine Summable.of_norm (this.congr fun i => ?_)
        rw [ENNReal.toReal_ofReal (by positivity), Real.norm_eq_abs, abs_mul]
      exact (Complex.continuous_exp.tendsto _).comp (((Complex.continuous_ofReal.tendsto _).comp h1.hasSum).mul_const _)
  refine tendsto_nhds_unique h2 ?_
  simp only [h1]
  exact (Complex.continuous_exp.tendsto _).comp ((((Complex.continuous_ofReal.tendsto _).comp hs2.hasSum).neg).div_const 2)

end CriticalFK.P604
