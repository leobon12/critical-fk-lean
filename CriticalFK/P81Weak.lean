import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Convergence of the Laplace transforms at the positive integers gives weak
convergence of laws on `[0,∞)`: polynomials in `e^{-y}` are dense on `[0,1]`. -/
noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology

namespace CriticalFK.P81

lemma exp_mem {y : ℝ} (hy : 0 ≤ y) : exp (-y) ∈ Icc (0:ℝ) 1 :=
  ⟨(exp_pos _).le, exp_le_one_iff.mpr (by linarith)⟩

lemma integrable_exp_comp {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : ∀ᵐ y ∂μ, 0 ≤ y)
    {g : ℝ → ℝ} (hg : Continuous g) : Integrable (fun y => g (exp (-y))) μ := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0:ℝ) 1) hg.continuousOn
  apply Integrable.of_bound (by fun_prop) C
  filter_upwards [hμ] with y hy using hC _ (exp_mem hy)

section
variable {μ : ℕ → Measure ℝ} {ν : Measure ℝ} [∀ n, IsProbabilityMeasure (μ n)]
  [IsProbabilityMeasure ν]

lemma polynomial_limit (hμ : ∀ n, ∀ᵐ y ∂μ n, 0 ≤ y) (hν : ∀ᵐ y ∂ν, 0 ≤ y)
    (hL : ∀ k : ℕ, 1 ≤ k → Tendsto (fun n => ∫ y, exp (-(k*y)) ∂μ n) atTop
      (𝓝 (∫ y, exp (-(k*y)) ∂ν))) (P : Polynomial ℝ) :
    Tendsto (fun n => ∫ y, P.eval (exp (-y)) ∂μ n) atTop (𝓝 (∫ y, P.eval (exp (-y)) ∂ν)) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simp only [Polynomial.eval_add]
    have h1 := hP.add hQ
    rw [← integral_add (integrable_exp_comp hν P.continuous)
      (integrable_exp_comp hν Q.continuous)] at h1
    refine h1.congr fun n => ?_
    rw [← integral_add (integrable_exp_comp (hμ n) P.continuous)
      (integrable_exp_comp (hμ n) Q.continuous)]
  | monomial k a =>
    simp only [Polynomial.eval_monomial, integral_const_mul]
    apply Tendsto.const_mul
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have he (y : ℝ) : exp (-y)^k = exp (-(k*y)) := by
        rw [← exp_nat_mul]; congr 1; ring
      simp only [he]
      exact hL k hk

lemma integral_sub_le {μ : Measure ℝ} [IsProbabilityMeasure μ] {f g : ℝ → ℝ} {C : ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (h : ∀ᵐ y ∂μ, |f y-g y| ≤ C) :
    |(∫ y, f y ∂μ)-∫ y, g y ∂μ| ≤ C := by
  rw [← integral_sub hf hg, ← Real.norm_eq_abs]
  have := norm_integral_le_of_norm_le_const (μ := μ) (f := fun y => f y-g y) h
  simpa using this

lemma continuous_limit (hμ : ∀ n, ∀ᵐ y ∂μ n, 0 ≤ y) (hν : ∀ᵐ y ∂ν, 0 ≤ y)
    (hL : ∀ k : ℕ, 1 ≤ k → Tendsto (fun n => ∫ y, exp (-(k*y)) ∂μ n) atTop
      (𝓝 (∫ y, exp (-(k*y)) ∂ν))) {g : ℝ → ℝ} (hg : Continuous g) :
    Tendsto (fun n => ∫ y, g (exp (-y)) ∂μ n) atTop (𝓝 (∫ y, g (exp (-y)) ∂ν)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn 0 1 g hg.continuousOn (ε/4)
    (by positivity)
  have h1 (m : Measure ℝ) [IsProbabilityMeasure m] (hm : ∀ᵐ y ∂m, 0 ≤ y) :
      |(∫ y, P.eval (exp (-y)) ∂m)-∫ y, g (exp (-y)) ∂m| ≤ ε/4 := by
    apply integral_sub_le (integrable_exp_comp hm P.continuous) (integrable_exp_comp hm hg)
    filter_upwards [hm] with y hy using (hP _ (exp_mem hy)).le
  filter_upwards [(Metric.tendsto_nhds.mp (polynomial_limit hμ hν hL P)) (ε/4) (by positivity)]
    with n hn
  rw [Real.dist_eq, abs_lt] at *
  have h2 := abs_le.mp (h1 (μ n) (hμ n))
  have h3 := abs_le.mp (h1 ν hν)
  constructor <;> linarith [hn.1, hn.2, h2.1, h2.2, h3.1, h3.2]

/-- A continuous cutoff which vanishes for `s ≤ 1/m`. -/
def chi (m : ℕ) (s : ℝ) : ℝ := min 1 (max 0 (m*s-1))

lemma chi_continuous (m : ℕ) : Continuous (chi m) := by unfold chi; fun_prop
lemma chi_nonneg (m : ℕ) (s : ℝ) : 0 ≤ chi m s := le_min zero_le_one (le_max_left _ _)
lemma chi_le (m : ℕ) (s : ℝ) : chi m s ≤ 1 := min_le_left _ _

lemma chi_tendsto {s : ℝ} (hs : 0 < s) : Tendsto (fun m : ℕ => chi m s) atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  have h : Tendsto (fun m : ℕ => (m:ℝ)*s) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hs
  filter_upwards [h.eventually_ge_atTop 2] with m hm
  rw [chi, min_eq_left]
  exact le_max_of_le_right (by linarith)

/-- A bounded test, cut off, is a continuous function of `e^{-y}`. -/
lemma cut_test (f : ℝ → ℝ) {m : ℕ} (hm : 1 ≤ m) (y : ℝ) :
    f (-log (max (exp (-y)) (1/m)))*chi m (exp (-y)) = f y*chi m (exp (-y)) := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  rcases le_total (exp (-y)) (1/m) with h | h
  · have : chi m (exp (-y)) = 0 := by
      have h1 := (le_div_iff₀ hm0).mp h
      rw [chi, max_eq_left (by linarith), min_eq_right zero_le_one]
    rw [this, mul_zero, mul_zero]
  · rw [max_eq_left h, log_exp, neg_neg]

theorem weak_of_laplace (hμ : ∀ n, ∀ᵐ y ∂μ n, 0 ≤ y) (hν : ∀ᵐ y ∂ν, 0 ≤ y)
    (hL : ∀ k : ℕ, 1 ≤ k → Tendsto (fun n => ∫ y, exp (-(k*y)) ∂μ n) atTop
      (𝓝 (∫ y, exp (-(k*y)) ∂ν))) (f : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun n => ∫ y, f y ∂μ n) atTop (𝓝 (∫ y, f y ∂ν)) := by
  have hdef : Tendsto (fun m : ℕ => ∫ y, ‖f‖*(1-chi m (exp (-y))) ∂ν) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ := ν)
      (F := fun (m : ℕ) y => ‖f‖*(1-chi m (exp (-y)))) (f := fun _ => 0) (fun _ => ‖f‖)
      (fun m => by
        have := chi_continuous m
        exact Continuous.aestronglyMeasurable (by fun_prop))
      (integrable_const _)
      (fun m => Eventually.of_forall fun y => by
        have h1 := chi_nonneg m (exp (-y))
        have h2 := chi_le m (exp (-y))
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (by linarith))]
        exact mul_le_of_le_one_right (norm_nonneg _) (by linarith))
      (Eventually.of_forall fun y => by
        simpa using ((chi_tendsto (exp_pos (-y))).const_sub 1).const_mul ‖f‖)
    simpa using h
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨m, hm1, hm2⟩ := ((eventually_ge_atTop 1).and
    (hdef.eventually (gt_mem_nhds (show 0 < ε/4 by positivity)))).exists
  have hchi := chi_continuous m
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm1
  have hgc : Continuous (fun s => f (-log (max s (1/m)))*chi m s) := by
    apply Continuous.mul _ hchi
    apply f.continuous.comp
    apply Continuous.neg
    apply Continuous.log (by fun_prop)
    intro s
    exact (lt_max_of_lt_right (by positivity)).ne'
  have h1 := continuous_limit hμ hν hL hgc
  have h2 := continuous_limit hμ hν hL (g := fun s => ‖f‖*(1-chi m s)) (by fun_prop)
  have key (l : Measure ℝ) [IsProbabilityMeasure l] (hl : ∀ᵐ y ∂l, 0 ≤ y) :
      |(∫ y, f y ∂l)-∫ y, f (-log (max (exp (-y)) (1/m)))*chi m (exp (-y)) ∂l| ≤
        ∫ y, ‖f‖*(1-chi m (exp (-y))) ∂l := by
    rw [← integral_sub (f.integrable l) (integrable_exp_comp hl hgc), ← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le (integrable_exp_comp (g := fun s => ‖f‖*(1-chi m s)) hl
      (by fun_prop))
    refine Eventually.of_forall fun y => ?_
    have h3 := chi_le m (exp (-y))
    rw [cut_test f hm1, show f y-f y*chi m (exp (-y)) = f y*(1-chi m (exp (-y))) by ring,
      norm_mul, Real.norm_of_nonneg (show 0 ≤ 1-chi m (exp (-y)) by linarith)]
    exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm y) (by linarith)
  filter_upwards [h2.eventually (gt_mem_nhds hm2),
    (Metric.tendsto_nhds.mp h1) (ε/4) (by positivity)] with n h3 h4
  rw [Real.dist_eq, abs_lt] at *
  have h5 := abs_le.mp (key (μ n) (hμ n))
  have h6 := abs_le.mp (key ν hν)
  constructor <;> linarith [h4.1, h4.2, h5.1, h5.2, h6.1, h6.2]

end
end CriticalFK.P81
