import CriticalFK.P97Cell

/-!
# P97: the restricted moment of a dyadic layer (clause 1 of U4.2-whitney)
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P97
open S04

/-- The first clause of the statement, for fixed `p` and `γ₀`, already with the power `-3/2`. -/
def LayerBound (p γ₀ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ m : ℕ, ∀ n : ℕ, 3 ≤ n → ∀ γ ∈ Ioo γ₀ 2, ∀ y : ℝ, 0 ≤ y →
    ∫⁻ h in barrier y, ∑ i ∈ Finset.range (2 ^ n), halfAreaBelow γ h (whitneyCell n i) ^ p
      ∂pinnedLaw ≤
    ENNReal.ofReal (C * Real.exp ((γ * p - 1) * y) *
      (1 + y + Real.log (2 + (n : ℝ))) ^ m * (n : ℝ) ^ (-(3 / 2 : ℝ)))

theorem lev_le_self {n : ℕ} (hn : 1 ≤ n) : (lev n : ℝ) ≤ n := by
  have h1 := lev_le hn
  have h2 := Real.log_two_lt_d9
  have h3 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith

theorem le_lev {n : ℕ} (hn : 3 ≤ n) : (n : ℝ) ≤ 5 * lev n := by
  have h1 := lt_lev n
  have h2 := Real.log_two_gt_d9
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h4 : (1 : ℝ) ≤ lev n := by exact_mod_cast one_le_lev hn
  nlinarith

theorem layer_bound (hB : U4_2_ballot) {p γ₀ : ℝ} (hp : 0 < p) (hγ₀ : 0 < γ₀) (hγp : 1 < γ₀ * p)
    {D : ℝ≥0∞} (hD : D < ⊤) (hloc : ∀ γ ∈ Ioo γ₀ 2, ∀ s x : ℝ, 0 < s →
      ∫⁻ h, locMass γ s x h ^ p ∂S01.wholePlaneLaw ≤ D) : LayerBound p γ₀ := by
  obtain ⟨C, hC, k, H⟩ := surv_integral hB hp hγ₀ hγp
  have hd0 : 0 ≤ D.toReal := ENNReal.toReal_nonneg
  set K : ℝ := 6 * 5 ^ (3 / 2 : ℝ) * C * (D.toReal + 1) with hK
  refine ⟨K, by positivity, k, fun n hn γ hγ y hy => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hγ0 : γ ∈ Ioo (0 : ℝ) 2 := ⟨hγ₀.trans hγ.1, hγ.2⟩
  have hm1 := one_le_lev hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hm0 : (0 : ℝ) < lev n := by exact_mod_cast hm1
  set E := Real.exp ((γ * p - 1) * y)
  set L := 1 + y + Real.log (2 + (n : ℝ)) with hL
  have hL0 : 0 ≤ L := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 + n by linarith); rw [hL]; linarith
  set d := (2 : ℝ) ^ (-(n : ℤ)) with hdd
  have hd : 0 < d := by positivity
  set N := (n : ℝ) ^ (-(3 / 2 : ℝ)) with hN
  have hN0 : 0 ≤ N := by positivity
  have e3 : (lev n : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 5 ^ (3 / 2 : ℝ) * N := by
    have h1 : ((n : ℝ) / 5) ≤ lev n := by linarith [le_lev hn]
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by norm_num)).trans (le_of_eq ?_)
    rw [Real.div_rpow hn0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 5), div_inv_eq_mul,
      mul_comm]
  have hcell : ∀ i ∈ Finset.range (2 ^ n),
      ∫⁻ h in barrier y, halfAreaBelow γ h (whitneyCell n i) ^ p ∂pinnedLaw ≤
      ENNReal.ofReal (d * (K * E * L ^ k * N)) := by
    intro i hi
    have hi' : i < 2 ^ n := Finset.mem_range.1 hi
    have hx : |ctr n i| ≤ 1 := (ctr_abs hi').trans (by norm_num)
    refine (cell_integral hγ0 hp hn1 hi' y).trans ?_
    refine (mul_le_mul' (H (lev n) hm1 (ctr n i) hx γ hγ y hy)
      (hloc γ hγ _ (ctr n i) (Real.exp_pos _))).trans ?_
    have e2' : 0 ≤ 1 + y + Real.log (2 + (lev n : ℝ)) := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ 2 + lev n by linarith); linarith
    rw [← ENNReal.ofReal_toReal hD.ne, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : Real.exp (-(lev n : ℝ)) ≤ 6 * d := scale_upper n
    have e2 : 1 + y + Real.log (2 + (lev n : ℝ)) ≤ L := by
      rw [hL]
      have := Real.log_le_log (by positivity : (0 : ℝ) < 2 + lev n)
        (by linarith [lev_le_self hn1] : 2 + (lev n : ℝ) ≤ 2 + n)
      linarith
    calc C * E * Real.exp (-(lev n : ℝ)) * (1 + y + Real.log (2 + (lev n : ℝ))) ^ k *
          (lev n : ℝ) ^ (-(3 / 2 : ℝ)) * D.toReal
        ≤ C * E * (6 * d) * L ^ k * (5 ^ (3 / 2 : ℝ) * N) * (D.toReal + 1) := by
          gcongr
          linarith
      _ = _ := by rw [hK]; ring
  have hmeas : ∀ i, Measurable fun h => halfAreaBelow γ h (whitneyCell n i) ^ p := fun i =>
    ((Measure.measurable_coe (measurableSet_cell n i)).comp (measurable_half γ)).pow_const p
  rw [lintegral_finsetSum _ fun i _ => hmeas i]
  refine (Finset.sum_le_sum hcell).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1
  have h2 : (2 : ℝ) ^ n * d = 1 := by
    rw [hdd, zpow_neg, zpow_natCast]; exact mul_inv_cancel₀ (by positivity)
  push_cast
  rw [← mul_assoc, h2, one_mul]

/-- Clause 1 in the form of the statement. -/
theorem clause_one {p γ₀ : ℝ} (H : LayerBound p γ₀) :
    ∀ b ∈ Ioo (2 / 3 : ℝ) 1, ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ,
      ∀ n : ℕ, N₀ ≤ n → 1 ≤ n → ∀ γ ∈ Ioo γ₀ 2, ∀ y : ℝ, 0 ≤ y →
        ∫⁻ h in barrier y,
          ∑ i ∈ Finset.range (2 ^ n), (halfAreaBelow γ h (whitneyCell n i)) ^ p ∂pinnedLaw
        ≤ ENNReal.ofReal (C * Real.exp ((γ * p - 1) * y) *
          (1 + y + Real.log (2 + (n : ℝ))) ^ m * (n : ℝ) ^ (-(3 * b / 2))) := by
  intro b hb
  obtain ⟨C, hC, m, h⟩ := H
  refine ⟨C, hC, m, 3, fun n hn hn1 γ hγ y hy => (h n hn γ hγ y hy).trans ?_⟩
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hL0 : 0 ≤ 1 + y + Real.log (2 + (n : ℝ)) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 + n by linarith); linarith
  have h2 := Real.rpow_le_rpow_of_exponent_le h1 (show -(3 / 2 : ℝ) ≤ -(3 * b / 2) by
    linarith [hb.2])
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h2 (by positivity))

end CriticalFK.P97
