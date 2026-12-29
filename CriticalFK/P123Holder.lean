import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! P123: Hölder's inequality for weighted sums, and the three-factor estimate. -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace CriticalFK.P123

/-- `(∑ c x)^p ≤ (∑ c)^{p-1} ∑ c x^p`. -/
theorem weighted_sum {ι : Type*} (c x : ι → ℝ≥0∞) {p : ℝ} (hp : 1 ≤ p) :
    (∑' k, c k * x k) ^ p ≤ (∑' k, c k) ^ (p - 1) * ∑' k, c k * x k ^ p := by
  rcases hp.eq_or_lt with rfl | hp1
  · simp
  let _ : MeasurableSpace ι := ⊤
  have hp0 : 0 < p := by linarith
  have hpq : p.HolderConjugate (p / (p - 1)) := Real.HolderConjugate.conjExponent hp1
  have hq0 : 0 < p / (p - 1) := div_pos hp0 (by linarith)
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (Measure.count (α := ι)) hpq.symm
    (f := fun k => c k ^ (1 / (p / (p - 1)))) (g := fun k => c k ^ (1 / p) * x k)
    (measurable_from_top).aemeasurable (measurable_from_top).aemeasurable
  simp only [lintegral_count, Pi.mul_apply] at h
  have e1 : ∀ k, c k ^ (1 / (p / (p - 1))) * (c k ^ (1 / p) * x k) = c k * x k := fun k => by
    rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity)]
    have : 1 / (p / (p - 1)) + 1 / p = 1 := by field_simp; ring
    rw [this, ENNReal.rpow_one]
  have e2 : ∀ k, (c k ^ (1 / (p / (p - 1)))) ^ (p / (p - 1)) = c k := fun k => by
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
  have e3 : ∀ k, (c k ^ (1 / p) * x k) ^ p = c k * x k ^ p := fun k => by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
  simp only [e1, e2, e3] at h
  refine (ENNReal.rpow_le_rpow h hp0.le).trans (le_of_eq ?_)
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
  congr 2
  field_simp

theorem weighted_sum_nat {ι : Type*} (c x : ι → ℝ≥0∞) (m : ℕ) :
    (∑' k, c k * x k) ^ (m + 1) ≤ (∑' k, c k) ^ m * ∑' k, c k * x k ^ (m + 1) := by
  have h := weighted_sum c x (p := ((m + 1 : ℕ) : ℝ)) (by push_cast; linarith [m.cast_nonneg (α := ℝ)])
  have e : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by push_cast; ring
  rw [e] at h
  simpa only [ENNReal.rpow_natCast] using h

theorem mul_pow_le (x y : ℝ≥0∞) : (x * y) ^ (5 : ℝ) ≤ x ^ 10 + y ^ 10 := by
  have h5 : (x * y) ^ (5 : ℝ) = x ^ 5 * y ^ 5 := by
    rw [← mul_pow, ← ENNReal.rpow_natCast]; norm_num
  rw [h5]
  rcases le_total x y with h | h
  · calc x ^ 5 * y ^ 5 ≤ y ^ 5 * y ^ 5 := by gcongr
      _ = y ^ 10 := by ring
      _ ≤ _ := le_add_self
  · calc x ^ 5 * y ^ 5 ≤ x ^ 5 * x ^ 5 := by gcongr
      _ = x ^ 10 := by ring
      _ ≤ _ := le_self_add

/-- The three-factor estimate: the first factor keeps the power `4/5` of its mean. -/
theorem three_factor {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {G A H : Ω → ℝ≥0∞}
    (hG : AEMeasurable G μ) (hA : AEMeasurable A μ) (hH : AEMeasurable H μ) :
    ∫⁻ ω, G ω * (A ω * H ω) ∂μ ≤ (∫⁻ ω, G ω ^ (5 / 4 : ℝ) ∂μ) ^ (4 / 5 : ℝ) *
      (∫⁻ ω, A ω ^ 10 ∂μ + ∫⁻ ω, H ω ^ 10 ∂μ) ^ (1 / 5 : ℝ) := by
  have hpq : (5 / 4 : ℝ).HolderConjugate 5 := by
    rw [Real.holderConjugate_iff]; norm_num
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hG (hA.mul hH)
  refine (le_of_eq (by rfl)).trans (h.trans ?_)
  rw [show (1 / (5 / 4) : ℝ) = 4 / 5 by norm_num]
  refine mul_le_mul_right (ENNReal.rpow_le_rpow ?_ (by norm_num)) _
  rw [← lintegral_add_left' (hA.pow_const 10)]
  exact lintegral_mono fun ω => mul_pow_le _ _

/-- A sum over the integers in two halves. -/
theorem tsum_int (f : ℤ → ℝ≥0∞) : ∑' k, f k = ∑' n : ℕ, f n + ∑' n : ℕ, f (-(n + 1)) :=
  tsum_of_nat_of_neg_add_one ENNReal.summable ENNReal.summable

theorem tsum_int_natAbs (f : ℕ → ℝ≥0∞) : ∑' k : ℤ, f k.natAbs ≤ 2 * ∑' n, f n := by
  rw [tsum_int, two_mul]
  have e : ∀ n : ℕ, (-((n : ℤ) + 1)).natAbs = n + 1 := fun n => by omega
  simp only [Int.natAbs_natCast, e]
  refine add_le_add le_rfl ?_
  exact ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective 1) f

theorem rpow_le_one_add {p : ℝ} (hp : 0 ≤ p) {m : ℕ} (hm : p ≤ m) (x : ℝ≥0∞) : x ^ p ≤ 1 + x ^ m := by
  rcases le_total x 1 with h | h
  · exact (ENNReal.rpow_le_one h hp).trans le_self_add
  · refine le_trans ?_ le_add_self
    rw [← ENNReal.rpow_natCast]
    exact ENNReal.rpow_le_rpow_of_exponent_le h hm

theorem add_pow_two (x y : ℝ≥0∞) (n : ℕ) : (x + y) ^ n ≤ 2 ^ n * (x ^ n + y ^ n) := by
  rcases le_total x y with h | h
  · calc (x + y) ^ n ≤ (2 * y) ^ n := by gcongr; rw [two_mul]; gcongr
      _ = 2 ^ n * y ^ n := mul_pow _ _ _
      _ ≤ _ := by gcongr; exact le_add_self
  · calc (x + y) ^ n ≤ (2 * x) ^ n := by gcongr; rw [two_mul]; gcongr
      _ = 2 ^ n * x ^ n := mul_pow _ _ _
      _ ≤ _ := by gcongr; exact le_self_add

end CriticalFK.P123
