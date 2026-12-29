import CriticalFK.F04CauchySemigroup
import CriticalFK.F04ProcessFacts
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Small-time limit of expectations of the increment of the Cauchy pair, for
functions which are quadratically small at the axes. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
namespace CriticalFK.P156
open F04

/-- Law of one coordinate at time `t`. -/
abbrev mu (t : ℝ≥0) : Measure ℝ := cauchyMeasure 0 (cauchyTimeScale t)

/-- Law of the pair at time `t`. -/
abbrev mu2 (t : ℝ≥0) : Measure (ℝ × ℝ) := (mu t).prod (mu t)

lemma integral_mu_scale {t : ℝ≥0} (ht : 0 < t) (f : ℝ → ℝ) :
    ∫ v, f v ∂mu t = ∫ v, f (t * v) ∂mu 1 := by
  have ht' : (0 : ℝ) < t := ht
  rw [Semigroup.integral_density ht, Semigroup.integral_density one_pos]
  have h := Measure.integral_comp_mul_left
    (fun u => cauchyPDFReal 0 (cauchyTimeScale 1) (u / t) * f u) (t : ℝ)
  simp only [mul_div_cancel_left₀ _ ht'.ne', smul_eq_mul] at h
  rw [h, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun u => ?_)
  simp only [cauchy_density, abs_of_pos (inv_pos.2 ht'), NNReal.coe_one, mul_one]
  have : 0 < u ^ 2 + (Real.pi / 2 * t) ^ 2 := by positivity
  have h2 : 0 < (u / t) ^ 2 + (Real.pi / 2) ^ 2 := by positivity
  field_simp

lemma integrable_env (C : ℝ) : Integrable (fun u : ℝ => C * min 1 (u ^ 2) / (2 * u ^ 2)) := by
  have h : Integrable (fun u : ℝ => |C| * (1 + u ^ 2)⁻¹) := integrable_inv_one_add_sq.const_mul _
  refine h.mono' (by fun_prop : Measurable _).aestronglyMeasurable (.of_forall fun u => ?_)
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  have hu2 : 0 < u ^ 2 := by positivity
  have hm : 0 ≤ min 1 (u ^ 2) := le_min zero_le_one hu2.le
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg hm, abs_of_pos (by positivity : 0 < 2 * u ^ 2),
    mul_div_assoc]
  gcongr
  rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
  rcases min_cases 1 (u ^ 2) with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h] <;> nlinarith

/-- One-axis half of the limit. -/
theorem half_limit {δ : ℕ → ℝ≥0} (hδ : ∀ n, 0 < δ n) (hδ0 : Tendsto δ atTop (𝓝 0))
    {ψ : ℕ → ℝ × ℝ → ℝ} (hm : ∀ n, Measurable (ψ n)) {C : ℝ}
    (hC : ∀ n u v, |ψ n (u, v)| ≤ C * min 1 (u ^ 2)) {a : ℝ → ℝ}
    (ha : ∀ᵐ u, ∀ v, Tendsto (fun n => ψ n (u, δ n * v)) atTop (𝓝 (a u))) :
    Tendsto (fun n => (∫ ξ, ψ n ξ ∂mu2 (δ n)) / δ n) atTop (𝓝 (∫ u, a u / (2 * u ^ 2))) := by
  have hC0 : 0 ≤ C := by simpa using (abs_nonneg _).trans (hC 0 1 0)
  have hC1 : ∀ n ξ, |ψ n ξ| ≤ C := fun n ξ => (hC n ξ.1 ξ.2).trans
    (mul_le_of_le_one_right hC0 (min_le_left _ _))
  set Ψ : ℕ → ℝ → ℝ := fun n u => ∫ v, ψ n (u, δ n * v) ∂mu 1 with hΨ
  have hΨm : ∀ n, StronglyMeasurable (Ψ n) := fun n =>
    StronglyMeasurable.integral_prod_right' (f := fun p : ℝ × ℝ => ψ n (p.1, δ n * p.2))
      (Measurable.stronglyMeasurable (by have := hm n; fun_prop))
  have hΨb : ∀ n u, |Ψ n u| ≤ C * min 1 (u ^ 2) := fun n u => by
    simpa using norm_integral_le_of_norm_le_const (μ := mu 1) (f := fun v => ψ n (u, δ n * v))
      (.of_forall fun v => hC n u _)
  have e : ∀ n, (∫ ξ, ψ n ξ ∂mu2 (δ n)) / δ n =
      ∫ u, Ψ n u / (2 * (u ^ 2 + (Real.pi / 2 * (δ n : ℝ)) ^ 2)) := by
    intro n
    have hd : (0 : ℝ) < δ n := hδ n
    rw [integral_prod _ (Integrable.of_bound (hm n).aestronglyMeasurable C (.of_forall (hC1 n)))]
    simp only [integral_mu_scale (hδ n) (fun v => ψ n (_, v))]
    rw [Semigroup.integral_density (hδ n), ← integral_div]
    refine integral_congr_ae (.of_forall fun u => ?_)
    simp only [cauchy_density]
    have : 0 < u ^ 2 + (Real.pi / 2 * (δ n : ℝ)) ^ 2 := by positivity
    simp only [hΨ]
    field_simp
  simp only [e]
  refine tendsto_integral_of_dominated_convergence (fun u => C * min 1 (u ^ 2) / (2 * u ^ 2))
    (fun n => ((hΨm n).measurable.div (by fun_prop)).aestronglyMeasurable) (integrable_env C)
    (fun n => ?_) ?_
  · filter_upwards [KernelLimit.ae_ne_zero] with u hu
    have hu2 : 0 < u ^ 2 := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 2 * (u ^ 2 + (Real.pi / 2 * (δ n : ℝ)) ^ 2))]
    exact div_le_div₀ (mul_nonneg hC0 (le_min zero_le_one hu2.le)) (hΨb n u) (by positivity)
      (by nlinarith [sq_nonneg (Real.pi / 2 * (δ n : ℝ))])
  · filter_upwards [ha, KernelLimit.ae_ne_zero] with u hu hu0
    have h1 : Tendsto (fun n => Ψ n u) atTop (𝓝 (a u)) := by
      have := tendsto_integral_of_dominated_convergence (μ := mu 1)
        (F := fun n v => ψ n (u, δ n * v)) (f := fun _ => a u) (fun _ => C)
        (fun n => (by have := hm n; fun_prop : Measurable _).aestronglyMeasurable)
        (integrable_const _) (fun n => .of_forall fun v => hC1 n _) (.of_forall hu)
      simpa using this
    refine h1.div ?_ (by positivity)
    have : Tendsto (fun n => (δ n : ℝ)) atTop (𝓝 0) := by simpa using NNReal.tendsto_coe.2 hδ0
    simpa using ((this.const_mul (Real.pi / 2)).pow 2).const_add (u ^ 2) |>.const_mul 2

/-- Both axes: functions bounded by `C (min 1 u² + min 1 v²)`. -/
theorem pair_limit {δ : ℕ → ℝ≥0} (hδ : ∀ n, 0 < δ n) (hδ0 : Tendsto δ atTop (𝓝 0))
    {φ : ℕ → ℝ × ℝ → ℝ} (hm : ∀ n, Measurable (φ n)) {C : ℝ}
    (hC : ∀ n u v, |φ n (u, v)| ≤ C * (min 1 (u ^ 2) + min 1 (v ^ 2))) {a b : ℝ → ℝ}
    (ha : ∀ᵐ u, ∀ v, Tendsto (fun n => φ n (u, δ n * v)) atTop (𝓝 (a u)))
    (hb : ∀ᵐ v, ∀ u, Tendsto (fun n => φ n (δ n * u, v)) atTop (𝓝 (b v))) :
    Tendsto (fun n => (∫ ξ, φ n ξ ∂mu2 (δ n)) / δ n) atTop
      (𝓝 ((∫ u, a u / (2 * u ^ 2)) + ∫ v, b v / (2 * v ^ 2))) := by
  have hC0 : 0 ≤ C := by
    have := (abs_nonneg _).trans (hC 0 1 1); norm_num at this; exact this
  have hδr : Tendsto (fun n => (δ n : ℝ)) atTop (𝓝 0) := by simpa using NNReal.tendsto_coe.2 hδ0
  have hsmall : ∀ u : ℝ, u ≠ 0 → ∀ v : ℝ, ∀ᶠ n in atTop, |δ n * v| < |u| := fun u hu v => by
    have : Tendsto (fun n => |δ n * v|) atTop (𝓝 0) := by simpa using (hδr.mul_const v).abs
    exact this.eventually_lt_const (abs_pos.2 hu)
  have hms : MeasurableSet {ξ : ℝ × ℝ | |ξ.2| < |ξ.1|} := measurableSet_lt measurable_snd.abs measurable_fst.abs
  have hms' : MeasurableSet {ξ : ℝ × ℝ | ¬ |ξ.1| < |ξ.2|} :=
    (measurableSet_lt measurable_fst.abs measurable_snd.abs).compl
  have hmin : ∀ {u v : ℝ}, |v| ≤ |u| → min 1 (v ^ 2) ≤ min 1 (u ^ 2) := fun h =>
    min_le_min le_rfl (sq_le_sq.2 h)
  have h1 := half_limit (C := 2 * C) hδ hδ0 (ψ := fun n => {ξ : ℝ × ℝ | |ξ.2| < |ξ.1|}.indicator (φ n))
    (fun n => (hm n).indicator hms) (a := a) (fun n u v => ?_) ?_
  · have h2 := half_limit (C := 2 * C) hδ hδ0
      (ψ := fun n ξ => {ξ : ℝ × ℝ | ¬ |ξ.1| < |ξ.2|}.indicator (fun ξ => φ n ξ.swap) ξ)
      (fun n => ((hm n).comp measurable_swap).indicator hms') (a := b) (fun n u v => ?_) ?_
    · refine (h1.add h2).congr fun n => ?_
      rw [← add_div]
      congr 1
      have hi : Integrable (φ n) (mu2 (δ n)) := by
        refine Integrable.of_bound (hm n).aestronglyMeasurable (C * 2) (.of_forall fun ξ => ?_)
        refine (hC n ξ.1 ξ.2).trans (mul_le_mul_of_nonneg_left ?_ hC0)
        linarith [min_le_left 1 (ξ.1 ^ 2), min_le_left 1 (ξ.2 ^ 2)]
      have hsw : ∫ ξ, {ξ : ℝ × ℝ | ¬ |ξ.1| < |ξ.2|}.indicator (fun ξ => φ n ξ.swap) ξ ∂mu2 (δ n) =
          ∫ ξ, {ξ : ℝ × ℝ | |ξ.2| < |ξ.1|}ᶜ.indicator (φ n) ξ ∂mu2 (δ n) := by
        rw [← integral_prod_swap]
        rfl
      rw [hsw, integral_indicator hms, integral_indicator hms.compl]
      exact integral_add_compl hms hi
    · simp only [indicator]
      split_ifs with h
      · have h' : |v| ≤ |u| := not_lt.1 h
        refine (hC n v u).trans ?_
        nlinarith [hmin h']
      · simp; positivity
    · filter_upwards [hb, KernelLimit.ae_ne_zero] with v hv hv0 u
      refine (hv u).congr' ?_
      filter_upwards [hsmall v hv0 u] with n hn
      rw [indicator_of_mem]; · rfl
      exact not_lt.2 hn.le
  · simp only [indicator]
    split_ifs with h
    · have h' : |v| ≤ |u| := le_of_lt h
      refine (hC n u v).trans ?_
      nlinarith [hmin h']
    · simp; positivity
  · filter_upwards [ha, KernelLimit.ae_ne_zero] with u hu hu0 v
    refine (hu v).congr' ?_
    filter_upwards [hsmall u hu0 v] with n hn
    rw [indicator_of_mem]; exact hn

end CriticalFK.P156
