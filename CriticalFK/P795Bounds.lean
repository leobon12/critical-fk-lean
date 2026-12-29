import CriticalFK.S49Statements1
import CriticalFK.S49Statements3

/-! P795: the elementary bounds: gauges, area windows, finiteness of one moment. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P795
open S49 ST3

/-- The product of the gauges of the two sides is at most the gauge of the total area. -/
theorem gauge_mul_le (x y : ℝ≥0∞) : (1 + x)⁻¹ * (1 + y)⁻¹ ≤ (1 + (x + y))⁻¹ := by
  rw [← ENNReal.mul_inv (Or.inl (by simp)) (Or.inr (by simp))]
  refine ENNReal.inv_le_inv.2 ?_
  calc 1 + (x + y) ≤ 1 + (x + y) + x * y := le_self_add
    _ = (1 + x) * (1 + y) := by ring

/-- The mean of the gauge is bounded below on compact sets of lengths. -/
theorem gaugeMass_lower (hG : S49.E1_gauge) {a b : ℝ} (ha : 0 < a) :
    ∃ m : ℝ≥0∞, 0 < m ∧ ∀ l ∈ Icc a b, m ≤ gaugeMass l := by
  refine ⟨ENNReal.ofReal (a ^ 2 / 6 * Real.exp (-(b ^ 2))), ENNReal.ofReal_pos.2 (by positivity),
    fun l hl => ?_⟩
  have hl0 : 0 < l := ha.trans_le hl.1
  rw [(hG l hl0).2.2]
  calc
    ENNReal.ofReal (a ^ 2 / 6 * Real.exp (-(b ^ 2)))
        = ∫⁻ _ in Icc (1 : ℝ) 2, ENNReal.ofReal (a ^ 2 / 6 * Real.exp (-(b ^ 2))) := by
          rw [setLIntegral_const, Real.volume_Icc]; norm_num
    _ ≤ ∫⁻ v in Icc (1 : ℝ) 2, ENNReal.ofReal (l ^ 2 / (v * (1 + v)) * Real.exp (-(l ^ 2) / v)) := by
          refine setLIntegral_mono' measurableSet_Icc fun v hv => ENNReal.ofReal_le_ofReal ?_
          have hv0 : 0 < v := one_pos.trans_le hv.1
          have h1 : a ^ 2 / 6 ≤ l ^ 2 / (v * (1 + v)) := by
            have hle : a ^ 2 ≤ l ^ 2 := pow_le_pow_left₀ ha.le hl.1 2
            have : v * (1 + v) ≤ 6 := by nlinarith [hv.1, hv.2]
            exact div_le_div₀ (by positivity) hle (by positivity) this
          have h2 : Real.exp (-(b ^ 2)) ≤ Real.exp (-(l ^ 2) / v) := by
            refine Real.exp_le_exp.2 ?_
            have hle : l ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hl0.le hl.2 2
            rw [neg_div, neg_le_neg_iff]
            exact (div_le_self (by positivity) hv.1).trans hle
          exact mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
    _ ≤ _ := lintegral_mono_set fun v hv => one_pos.trans_le hv.1

/-- One positive moment, of order at most 1, is finite. -/
theorem moment_finite (hB : S49.E4_bound) :
    ∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧ ∫⁻ t : ℝ, seamMoment p t < ⊤ := by
  obtain ⟨q, p₁, C, hq, hq', hp₁, hC, H⟩ := hB
  have hp : 0 < min p₁ 1 := lt_min hp₁ one_pos
  refine ⟨min p₁ 1, hp, min_le_right _ _, ?_⟩
  set p := min p₁ 1
  have hr : (Module.finrank ℝ ℝ : ℝ) < 3 / (2 * q) := by
    rw [Module.finrank_self, Nat.cast_one, lt_div_iff₀ (by linarith)]; linarith
  have hi : Integrable (fun x : ℝ => (1 + ‖x‖) ^ (-(3 / (2 * q)))) volume :=
    integrable_one_add_norm hr
  have hi' := (hi.comp_mul_left' (pow_pos hp 2).ne').const_mul C
  refine lt_of_le_of_lt (lintegral_mono fun t => ?_) hi'.lintegral_lt_top
  have h := H p ⟨hp, min_le_left _ _⟩ (p ^ 2 * t)
  rw [mul_div_cancel_left₀ _ (pow_pos hp 2).ne'] at h
  refine h.trans (le_of_eq ?_)
  rw [Real.norm_eq_abs, neg_div]

/-- The series over the logarithmic area windows converges. -/
theorem windows_summable {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    ∑' k : ℤ, ENNReal.ofReal (Real.exp ((k + 1) * p / 2) / (1 + Real.exp k)) < ⊤ := by
  have hsum : Summable fun k : ℤ => Real.exp (p / 2) * Real.exp (-(p / 2)) ^ k.natAbs := by
    refine Summable.mul_left _ ?_
    have hg : Summable fun n : ℕ => Real.exp (-(p / 2)) ^ n :=
      summable_geometric_of_lt_one (Real.exp_pos _).le (by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith))
    exact Summable.of_nat_of_neg (by simpa using hg) (by simpa using hg)
  have hle : ∀ k : ℤ, Real.exp ((k + 1) * p / 2) / (1 + Real.exp k) ≤
      Real.exp (p / 2) * Real.exp (-(p / 2)) ^ k.natAbs := by
    intro k
    rw [← Real.exp_nat_mul, ← Real.exp_add, Nat.cast_natAbs, Int.cast_abs]
    rcases le_total 0 k with hk | hk
    · have hk' : (0 : ℝ) ≤ k := by exact_mod_cast hk
      rw [abs_of_nonneg hk']
      calc _ ≤ Real.exp ((k + 1) * p / 2) / Real.exp k :=
            div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _)
              (le_add_of_nonneg_left zero_le_one)
        _ = Real.exp ((k + 1) * p / 2 - k) := (Real.exp_sub _ _).symm
        _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)
    · have hk' : (k : ℝ) ≤ 0 := by exact_mod_cast hk
      rw [abs_of_nonpos hk']
      calc _ ≤ Real.exp ((k + 1) * p / 2) :=
            div_le_self (Real.exp_pos _).le (le_add_of_nonneg_right (Real.exp_pos _).le)
        _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)
  exact lt_of_le_of_lt (ENNReal.tsum_le_tsum fun k => ENNReal.ofReal_le_ofReal (hle k))
    hsum.tsum_ofReal_lt_top

#print axioms gaugeMass_lower
#print axioms moment_finite
#print axioms windows_summable
end CriticalFK.P795
