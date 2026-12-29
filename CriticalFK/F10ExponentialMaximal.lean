import CriticalFK.F10Landing
import Mathlib.Analysis.SpecialFunctions.Exp

/-! A finite-word exponential maximal inequality, including subprobability kernels. -/
noncomputable section
open scoped ENNReal BigOperators
namespace CriticalFK.F10

theorem wordMass_le_one_of_sum_le (q : ℤ → ℝ≥0∞) (hq : (∑' z, q z) ≤ 1)
    (n : ℕ) (E : (Fin n → ℤ) → Prop) : wordMass q n E ≤ 1 := by
  classical
  calc
    wordMass q n E ≤ ∑' v : Fin n → ℤ, wordWeight q v := by
      apply ENNReal.tsum_le_tsum
      intro v
      split_ifs <;> simp
    _ = ∏ _ : Fin n, ∑' z, q z := tsum_prod_fin n (fun _ => ℤ) (fun _ => q)
    _ ≤ ∏ _ : Fin n, (1 : ℝ≥0∞) := Finset.prod_le_prod' (fun _ _ => hq)
    _ = 1 := by simp

def exponentialCrossing {n : ℕ} (v : Fin n → ℤ) (θ r b : ℝ) : Prop :=
  ∃ t : ℕ, t ≤ n ∧ b ≤ r + θ * (partialSum v t : ℝ)

theorem exponentialCrossing_cons {n : ℕ} (z : ℤ) (v : Fin n → ℤ)
    {θ r b : ℝ} (hr : r < b) :
    exponentialCrossing (Fin.cons z v) θ r b ↔ exponentialCrossing v θ (r + θ * z) b := by
  constructor
  · rintro ⟨t, ht, hb⟩
    cases t with
    | zero => simp at hb; linarith
    | succ t =>
      refine ⟨t, by omega, ?_⟩
      simpa only [partialSum_cons_succ, Int.cast_add, mul_add, add_assoc] using hb
  · rintro ⟨t, ht, hb⟩
    refine ⟨t + 1, by omega, ?_⟩
    simpa only [partialSum_cons_succ, Int.cast_add, mul_add, add_assoc] using hb

theorem wordMass_exponential_maximal (q : ℤ → ℝ≥0∞) (hq : (∑' z, q z) ≤ 1)
    (θ K : ℝ) (hK : 0 ≤ K)
    (hm : (∑' z : ℤ, q z * ENNReal.ofReal (Real.exp (θ * z))) ≤ ENNReal.ofReal (Real.exp K))
    (n : ℕ) (r b : ℝ) :
    wordMass q n (fun v => exponentialCrossing v θ r b) ≤
      ENNReal.ofReal (Real.exp ((n : ℝ) * K + r - b)) := by
  classical
  induction n generalizing r with
  | zero =>
    by_cases hr : b ≤ r
    · apply (wordMass_le_one_of_sum_le q hq 0 _).trans
      rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      simpa using Real.one_le_exp (by linarith : 0 ≤ (0 : ℝ) * K + r - b)
    · have he : wordMass q 0 (fun v => exponentialCrossing v θ r b) = 0 := by
        simp [wordMass, exponentialCrossing, hr]
      rw [he]
      exact bot_le
  | succ n ih =>
    by_cases hr : b ≤ r
    · apply (wordMass_le_one_of_sum_le q hq (n + 1) _).trans
      rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      apply Real.one_le_exp
      have : 0 ≤ (↑(n + 1) : ℝ) * K := mul_nonneg (by positivity) hK
      linarith
    · have hlt : r < b := lt_of_not_ge hr
      rw [wordMass_cons]
      calc
        _ ≤ ∑' z : ℤ, q z * ENNReal.ofReal (Real.exp ((n : ℝ) * K + (r + θ * z) - b)) := by
          apply ENNReal.tsum_le_tsum
          intro z
          apply mul_le_mul' le_rfl
          simpa only [wordMass, exponentialCrossing_cons z _ hlt] using ih (r + θ * z)
        _ = ENNReal.ofReal (Real.exp ((n : ℝ) * K + r - b)) *
            ∑' z : ℤ, q z * ENNReal.ofReal (Real.exp (θ * z)) := by
          rw [← ENNReal.tsum_mul_left]
          apply tsum_congr
          intro z
          rw [show (n : ℝ) * K + (r + θ * z) - b = ((n : ℝ) * K + r - b) + θ * z by ring,
            Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
          ring
        _ ≤ ENNReal.ofReal (Real.exp ((n : ℝ) * K + r - b)) * ENNReal.ofReal (Real.exp K) :=
          mul_le_mul' le_rfl hm
        _ = _ := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          congr 2
          push_cast
          ring

end CriticalFK.F10
