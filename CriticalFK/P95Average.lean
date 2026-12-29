import CriticalFK.P95Pin
import CriticalFK.P40PlaneBridge
import CriticalFK.P40CircleBounds
import CriticalFK.P06CircleWalk
import IGBlueprint.Lib.N76_1ReflectionRead
import LQGMetric.Field.CircleAvgBridge

/-! Semicircle averages of the pinned Neumann field: almost surely
`√2` times differences of whole-plane circle averages, and their exact
covariance `2 min(i,j) + 2 log 4` along the integer scales. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.S03F1
open LQGMetric (circleAvg)
open scoped ENNReal Classical RealInnerProductSpace ComplexConjugate

namespace CriticalFK.P95

lemma even_circle {r : ℝ} (hr : 0 < r) (x : ℝ) (n : ℕ) :
    evenTest (⊤ : Window) (circleTest (U := ⊤) (x : ℂ) r n) =
      √2 • circleTest (U := ⊤) (x : ℂ) r n := by
  ext z
  have h1 := Lib.N76_1Fin.circleTest_apply (U := ⊤) (z := (x : ℂ)) (n := n) hr (subset_univ _)
  have h2 : circleTest (U := ⊤) (x : ℂ) r n (star z) = circleTest (U := ⊤) (x : ℂ) r n z := by
    rw [h1, h1]
    exact Lib.N76_1ReflectionRead.real_kernel_conj _ x r z
  change (√2)⁻¹ * (asTest ⊤ (circleTest (U := ⊤) (x : ℂ) r n) z +
    asTest ⊤ (fun z => circleTest (U := ⊤) (x : ℂ) r n (star z)) z) =
      √2 * circleTest (U := ⊤) (x : ℂ) r n z
  rw [asTest_apply le_rfl, exists_flip star_top le_rfl, h2]
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h4 : √2 ≠ 0 := by positivity
  field_simp
  rw [h3]; ring

/-- All semicircle averages of the folded field at once. -/
lemma average_fold {h : PlaneField} (H : P40.PlaneCircleGood h) (t x : ℝ) :
    S04.semicircleAverage (fold h) t x =
      √2 * (circleAvg h (Real.exp (-t)) (x : ℂ) - circleAvg h 4 0) := by
  have hr := Real.exp_pos (-t)
  refine Lib.N76_1CirclePatch.scalarLimit_eq ?_
  refine (((H (x : ℂ) _ hr).1.sub_const (circleAvg h 4 0)).const_mul √2).congr fun n => ?_
  have hm : ∫ w, circleTest (U := ⊤) (x : ℂ) (Real.exp (-t)) n w = 1 :=
    (P40.circleTest_mass hr (subset_univ _)).2
  rw [circleTerm, ite_eq_left ⟨hr, subset_univ _⟩, fold, evenFld_eval star_top le_rfl,
    even_circle hr, map_smul, shift_eval, hm, smul_eq_mul]
  ring

/-! ### The covariance -/

open LQGMetric.CircleAvg

lemma circCov_four {r x : ℝ} (hr : 0 < r) (hx : |x| + r ≤ 4) :
    circCov (x : ℂ) r 0 4 = Real.log 4 := by
  refine Real.circleAverage_const_on_circle fun u hu => ?_
  rw [circLog_eq_log_max (by norm_num), zero_sub, norm_neg, max_eq_left]
  rw [abs_of_pos hr, mem_sphere_iff_norm] at hu
  have := norm_add_le (u - (x : ℂ)) (x : ℂ)
  rw [sub_add_cancel, hu, Complex.norm_real, Real.norm_eq_abs] at this
  linarith

lemma circCov_same (z : ℂ) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    circCov z r z s = Real.log (max r s) := by
  refine Real.circleAverage_const_on_circle fun u hu => ?_
  rw [abs_of_pos hr, mem_sphere_iff_norm] at hu
  rw [circLog_eq_log_max hs, norm_sub_rev, hu, max_comm]

open HigherDimLFPP PositiveQMetric

/-- The vector of the average of radius `e^{-i}` at `x`, minus the one of radius four at zero. -/
def vec (κ : Rd 2 → ℝ) (x : ℝ) (i : ℕ) : WhiteNoiseIndex 2 :=
  circVec κ (Real.exp (-(i : ℝ))) (x : ℂ) - circVec κ 4 0

lemma inner_vec {κ : Rd 2 → ℝ} (hκ : IsLFPPKernel κ) {x : ℝ} (hx : |x| ≤ 1) (i j : ℕ) :
    ⟪vec κ x i, vec κ x j⟫ = (min i j : ℕ) + Real.log 4 := by
  have h4 : (0 : ℝ) < 4 := by norm_num
  have hp : ∀ k : ℕ, 0 < Real.exp (-(k : ℝ)) := fun k => Real.exp_pos _
  have hg : ∀ k : ℕ, |x| + Real.exp (-(k : ℝ)) ≤ 4 := fun k => by
    have : Real.exp (-(k : ℝ)) ≤ 1 := Real.exp_le_one_iff.2 (by simp)
    linarith
  simp only [vec, inner_sub_left, inner_sub_right, inner_circVec hκ (hp _) (hp _),
    inner_circVec hκ (hp _) h4, inner_circVec hκ h4 (hp _), inner_circVec hκ h4 h4,
    gffCircleCov_eq_incCov (hp _) (hp _), gffCircleCov_eq_incCov (hp _) h4,
    gffCircleCov_eq_incCov h4 (hp _), gffCircleCov_eq_incCov h4 h4, incCov]
  rw [circCov_comm h4 (hp j) 0 (x : ℂ), circCov_four (hp i) (hg i), circCov_four (hp j) (hg j),
    circCov_same _ h4 h4, circCov_same _ (hp i) (hp j), max_self]
  rcases le_total i j with hij | hji
  · have hijR : (i : ℝ) ≤ j := by exact_mod_cast hij
    rw [max_eq_left (Real.exp_le_exp.2 (by linarith)), Real.log_exp, min_eq_left hij]
    ring
  · have hjiR : (j : ℝ) ≤ i := by exact_mod_cast hji
    rw [max_eq_right (Real.exp_le_exp.2 (by linarith)), Real.log_exp, min_eq_right hji]
    ring

/-- The averages as a walk with an orthogonal initial coordinate. -/
lemma walk {κ : Rd 2 → ℝ} (hκ : IsLFPPKernel κ) {x : ℝ} (hx : |x| ≤ 1) :
    ∃ (s : ℕ → WhiteNoiseIndex 2) (f : WhiteNoiseIndex 2),
      (∀ i, P06.semicircleVector s f i = √2 • vec κ x i) ∧
      ‖f‖ = √(2 * Real.log 4) ∧
      (∀ n, SubcriticalLimit.Mx.IsWalk s n) ∧ ∀ i, ⟪s i, f⟫ = 0 := by
  have hv := inner_vec hκ hx
  have hL : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  refine ⟨fun i => vec κ x i - vec κ x 0, √2 • vec κ x 0, fun i => ?_, ?_, ?_, ?_⟩
  · simp only [P06.semicircleVector, smul_sub, sub_add_cancel]
  · have hv0 : ‖vec κ x 0‖ ^ 2 = Real.log 4 := by
      rw [← real_inner_self_eq_norm_sq, hv]; simp
    rw [← hv0, Real.sqrt_mul (by norm_num), Real.sqrt_sq (norm_nonneg _), norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2)]
  · intro n i hi j hj
    simp only [inner_sub_left, inner_sub_right, hv, Nat.min_zero, Nat.zero_min, Nat.cast_zero]
    ring
  · intro i
    simp only [inner_sub_left, real_inner_smul_right, hv, Nat.min_zero, Nat.cast_zero, zero_add,
      sub_self]

end CriticalFK.P95
