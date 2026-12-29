import CriticalFK.F10TruncatedMGF
import CriticalFK.F10RangeGeometry

/-! Maximal and endpoint-range estimates for the truncated walk. -/
noncomputable section
open scoped ENNReal BigOperators
namespace CriticalFK.F10

theorem truncatedWeight_le (N : ℕ) (z : ℤ) : truncatedWeight N z ≤ rawWeight z := by
  unfold truncatedWeight
  split_ifs <;> simp

theorem wordWeight_truncated {n : ℕ} (N : ℕ) (v : Fin n → ℤ) :
    wordWeight (truncatedWeight N) v =
      if ∀ i, (v i).natAbs ≤ N then wordWeight rawWeight v else 0 := by
  classical
  by_cases h : ∀ i, (v i).natAbs ≤ N
  · simp [wordWeight, truncatedWeight, h]
  · rw [if_neg h]
    obtain ⟨i, hi⟩ := not_forall.mp h
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [truncatedWeight, hi]

theorem wordMass_truncated (N n : ℕ) (E : (Fin n → ℤ) → Prop) :
    wordMass (truncatedWeight N) n E =
      wordMass rawWeight n (fun v => E v ∧ ∀ i, (v i).natAbs ≤ N) := by
  classical
  unfold wordMass
  apply tsum_congr
  intro v
  rw [wordWeight_truncated]
  by_cases he : E v <;> by_cases hb : ∀ i, (v i).natAbs ≤ N <;> simp [he, hb]

theorem largePartialSum_crossing {n N : ℕ} (hN : 0 < N) (v : Fin n → ℤ) (H : ℝ) :
    largePartialSum v H →
      exponentialCrossing v (1 / N) 0 (H / N) ∨
      exponentialCrossing v (-(1 / N)) 0 (H / N) := by
  rintro ⟨t, ht, hH⟩
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN
  rcases lt_abs.mp hH with hp | hm
  · left
    refine ⟨t, ht, ?_⟩
    have h := (div_le_div_iff_of_pos_right hNp).mpr hp.le
    simpa only [zero_add, one_div, div_eq_mul_inv, mul_comm, mul_one] using h
  · right
    refine ⟨t, ht, ?_⟩
    have h := (div_le_div_iff_of_pos_right hNp).mpr (show H ≤ -(partialSum v t : ℝ) by linarith)
    simpa only [zero_add, one_div, div_eq_mul_inv, neg_mul, mul_neg, mul_comm, mul_one] using h

theorem truncated_maximal_bound {N : ℕ} (hN : 1 ≤ N) {K : ℝ} (hK : 0 ≤ K)
    (hm : ∀ θ : ℝ, |θ| ≤ 1 / N →
      (∑' z : ℤ, truncatedWeight N z * ENNReal.ofReal (Real.exp (θ * z))) ≤ ENNReal.ofReal (Real.exp K))
    (n : ℕ) (H : ℝ) :
    wordMass (truncatedWeight N) n (fun v => largePartialSum v H) ≤
      2 * ENNReal.ofReal (Real.exp ((n : ℝ) * K - H / N)) := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have h1 : |(1 : ℝ) / N| ≤ 1 / N := by rw [abs_of_nonneg (by positivity)]
  have h2 : |-(1 / (N : ℝ))| ≤ 1 / N := by rw [abs_neg]; exact h1
  calc
    _ ≤ wordMass (truncatedWeight N) n (fun v =>
        exponentialCrossing v (1 / N) 0 (H / N) ∨ exponentialCrossing v (-(1 / N)) 0 (H / N)) :=
      wordMass_mono _ _ _ _ (fun v => largePartialSum_crossing (by omega) v H)
    _ ≤ wordMass (truncatedWeight N) n (fun v => exponentialCrossing v (1 / N) 0 (H / N)) +
        wordMass (truncatedWeight N) n (fun v => exponentialCrossing v (-(1 / N)) 0 (H / N)) :=
      wordMass_or_le _ _ _ _
    _ ≤ ENNReal.ofReal (Real.exp ((n : ℝ) * K - H / N)) +
        ENNReal.ofReal (Real.exp ((n : ℝ) * K - H / N)) := by
      apply add_le_add
      · simpa only [add_zero] using wordMass_exponential_maximal _ (truncatedWeight_sum_le N)
          (1 / N) K hK (hm _ h1) n 0 (H / N)
      · simpa only [add_zero] using wordMass_exponential_maximal _ (truncatedWeight_sum_le N)
          (-(1 / N)) K hK (hm _ h2) n 0 (H / N)
    _ = _ := (two_mul _).symm

theorem truncated_pointMass_range {N : ℕ} (hN : 1 ≤ N) {K : ℝ} (hK : 0 ≤ K)
    (hm : ∀ θ : ℝ, |θ| ≤ 1 / N →
      (∑' z : ℤ, truncatedWeight N z * ENNReal.ofReal (Real.exp (θ * z))) ≤ ENNReal.ofReal (Real.exp K))
    (m n : ℕ) (y : ℤ) {H : ℝ} (hH : 0 ≤ H) (B : ℝ≥0∞)
    (hleft : ∀ z : ℤ, wordMass rawWeight m (fun v => partialSum v m = z) ≤ B)
    (hright : ∀ z : ℤ, wordMass rawWeight n (fun v => partialSum v n = z) ≤ B) :
    wordMass (truncatedWeight N) (m + n)
      (fun v => partialSum v (m + n) = y ∧ 4 * H < oscillation v) ≤
        4 * B * ENNReal.ofReal (Real.exp (((m + n : ℕ) : ℝ) * K - H / N)) := by
  have hmass := pointMass_large_range_split (truncatedWeight N) m n y hH B
    (fun z => (wordMass_mono_weight (truncatedWeight_le N) _ _).trans (hleft z))
    (fun z => (wordMass_mono_weight (truncatedWeight_le N) _ _).trans (hright z))
  have hml : wordMass (truncatedWeight N) m (fun v => largePartialSum v H) ≤
      2 * ENNReal.ofReal (Real.exp (((m + n : ℕ) : ℝ) * K - H / N)) := by
    apply (truncated_maximal_bound hN hK hm m H).trans
    apply mul_le_mul' le_rfl
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have h := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hK
    push_cast
    nlinarith
  have hmr : wordMass (truncatedWeight N) n (fun v => largePartialSum v H) ≤
      2 * ENNReal.ofReal (Real.exp (((m + n : ℕ) : ℝ) * K - H / N)) := by
    apply (truncated_maximal_bound hN hK hm n H).trans
    apply mul_le_mul' le_rfl
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have h := mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hK
    push_cast
    nlinarith
  calc
    _ ≤ _ := hmass
    _ ≤ B * (2 * ENNReal.ofReal (Real.exp (((m + n : ℕ) : ℝ) * K - H / N)) +
        2 * ENNReal.ofReal (Real.exp (((m + n : ℕ) : ℝ) * K - H / N))) :=
      mul_le_mul' le_rfl (add_le_add hml hmr)
    _ = _ := by ring

end CriticalFK.F10
