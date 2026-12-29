import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed

/-! The generating function of a sequence with `(n+1) q_{n+1} = ∑_{i+j=n} p_{i+1} q_j`. -/

noncomputable section
open Set Finset
namespace CriticalFK.P185

lemma summable_bdd (c : ℕ → ℝ) (hc : ∀ n, |c n| ≤ 1) {y : ℝ} (hy : |y| < 1) :
    Summable fun n => ‖c n * y ^ n‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    (summable_geometric_of_lt_one (abs_nonneg y) hy)
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  exact mul_le_of_le_one_left (by positivity) (hc n)

/-- Term by term derivative of a power series with `n c_n` bounded by `n`. -/
lemma hasDerivAt_series (c : ℕ → ℝ) (hc : ∀ n, |c n| ≤ 1) {y : ℝ} (hy : |y| < 1) :
    HasDerivAt (fun z => ∑' n, c n * z ^ n) (∑' n : ℕ, ((n : ℝ) + 1) * c (n + 1) * y ^ n) y := by
  obtain ⟨r, hr, hr1⟩ := exists_between hy
  have hr0 : 0 < r := (abs_nonneg y).trans_lt hr
  have hs : Summable fun n : ℕ => (n : ℝ) * r ^ (n - 1) := by
    rw [← summable_nat_add_iff 1]
    have h1 : Summable fun n : ℕ => (n : ℝ) * r ^ n := by
      simpa using summable_pow_mul_geometric_of_norm_lt_one 1
        (show ‖r‖ < 1 by rwa [Real.norm_eq_abs, abs_of_pos hr0])
    refine (h1.add (summable_geometric_of_lt_one hr0.le hr1)).congr fun n => ?_
    simp; ring
  have hb : ∀ (n : ℕ) (x : ℝ), x ∈ Ioo (-r) r →
      ‖c n * ((n : ℝ) * x ^ (n - 1))‖ ≤ (n : ℝ) * r ^ (n - 1) := by
    intro n x hx
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Nat.abs_cast]
    refine (mul_le_of_le_one_left (by positivity) (hc n)).trans ?_
    gcongr
    exact (abs_lt.2 hx).le
  have hyr : y ∈ Ioo (-r) r := abs_lt.1 hr
  have h := hasDerivAt_tsum_of_isPreconnected (g := fun n z => c n * z ^ n)
    (g' := fun n x => c n * ((n : ℝ) * x ^ (n - 1))) hs isOpen_Ioo isPreconnected_Ioo
    (fun n x _ => (hasDerivAt_pow n x).const_mul (c n)) hb hyr
    (summable_bdd c hc hy).of_norm hyr
  refine h.congr_deriv ?_
  rw [(Summable.of_norm_bounded hs fun n => hb n y hyr).tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, Nat.add_sub_cancel]
  exact tsum_congr fun n => by push_cast; ring

theorem exp_of_recurrence (p q : ℕ → ℝ) (hp : ∀ n, |p n| ≤ 1) (hq : ∀ n, |q n| ≤ 1)
    (q0 : q 0 = 1)
    (h : ∀ n : ℕ, ((n : ℝ) + 1) * q (n + 1) = ∑ x ∈ antidiagonal n, p x.1 * q x.2)
    {z : ℝ} (hz : |z| < 1) :
    ∑' n, q n * z ^ n = Real.exp (∑' k : ℕ, z ^ (k + 1) / (k + 1) * p k) := by
  let c : ℕ → ℝ := fun n => p (n - 1) / n
  have hc : ∀ n, |c n| ≤ 1 := by
    intro n
    simp only [c]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [abs_div, Nat.abs_cast]
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      exact div_le_one_of_le₀ ((hp _).trans this) (by positivity)
  let f : ℝ → ℝ := fun z => ∑' n, q n * z ^ n
  let g : ℝ → ℝ := fun z => ∑' n, c n * z ^ n
  have hg : ∀ y : ℝ, |y| < 1 → HasDerivAt g (∑' n, p n * y ^ n) y := by
    intro y hy
    refine (hasDerivAt_series c hc hy).congr_deriv ?_
    refine tsum_congr fun n => ?_
    simp only [c, Nat.add_sub_cancel]
    push_cast
    field_simp
  have hf : ∀ y : ℝ, |y| < 1 → HasDerivAt f ((∑' n, p n * y ^ n) * f y) y := by
    intro y hy
    refine (hasDerivAt_series q hq hy).congr_deriv (Eq.symm ?_)
    rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (summable_bdd p hp hy)
      (summable_bdd q hq hy)]
    refine tsum_congr fun n => ?_
    rw [h, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [← Finset.mem_antidiagonal.1 hx, pow_add]; ring
  have hF : ∀ y ∈ Ioo (-1 : ℝ) 1, HasDerivAt (fun y => f y * Real.exp (-g y)) 0 y := by
    intro y hy
    have hy' := abs_lt.2 hy
    refine ((hf y hy').mul (hg y hy').neg.exp).congr_deriv ?_
    ring
  have hconst := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun y hy => (hF y hy).differentiableAt.differentiableWithinAt)
    (fun y hy => (hF y hy).deriv) (abs_lt.1 hz) (show (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 by simp)
  have f0 : f 0 = 1 := by
    simp only [f]
    rw [tsum_eq_single 0 (by intro n hn; simp [hn])]; simp [q0]
  have g0 : g 0 = 0 := by
    simp only [g]
    rw [tsum_eq_single 0 (by intro n hn; simp [hn])]; simp [c]
  have gz : g z = ∑' k : ℕ, z ^ (k + 1) / (k + 1) * p k := by
    simp only [g]
    rw [(summable_bdd c hc hz).of_norm.tsum_eq_zero_add]
    simp only [c, Nat.cast_zero, div_zero, zero_mul, zero_add, Nat.add_sub_cancel]
    exact tsum_congr fun n => by push_cast; ring
  simp only [f0, g0, neg_zero, Real.exp_zero, mul_one] at hconst
  rw [← gz]
  change f z = _
  rw [Real.exp_neg] at hconst
  field_simp at hconst
  exact hconst

end CriticalFK.P185
