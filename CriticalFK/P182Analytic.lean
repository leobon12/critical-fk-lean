import CriticalFK.S03StatementsAnalytic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Bounds for `f k f (p-k) / f p` from the two-sided perimeter bound of U3.criticalDisk. -/
noncomputable section
open Real Filter Topology
namespace CriticalFK.P182
open S03

/-- Telescoping lower bound of the logarithmic sum. -/
theorem log_sum_lower (m : ℕ) (hm : 1 ≤ m) :
    (log (m + 2) ^ 2 - log 3 ^ 2) / 2 ≤ ∑ k ∈ Finset.Ico 2 (m + 1), log (k + 2) / (k + 1) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top (by omega)]
    push_cast
    have h0 : (0 : ℝ) < m + 2 := by positivity
    have h1 : log (m + 1 + 2) - log (m + 2) ≤ 1 / (m + 2) := by
      rw [← log_div (by positivity) (by positivity)]
      calc _ ≤ (m + 1 + 2 : ℝ) / (m + 2) - 1 := log_le_sub_one_of_pos (by positivity)
        _ = _ := by field_simp; ring
    have h2 : 0 ≤ log (m + 2 : ℝ) := log_nonneg (by linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)])
    have h3 : log (m + 2 : ℝ) ≤ log (m + 1 + 2) := log_le_log h0 (by linarith)
    have h4 : (log (m + 1 + 2) ^ 2 - log (m + 2 : ℝ) ^ 2) / 2 ≤ log (m + 1 + 2) / (m + 1 + 1) := by
      have e : (m + 1 + 1 : ℝ) = m + 2 := by ring
      rw [e, div_eq_mul_one_div (log (m + 1 + 2 : ℝ))]
      nlinarith
    linarith

section
variable {C₁ C₂ : ℝ} (h1 : 0 < C₁) (h2 : 0 < C₂)
  (hf : ∀ p : ℕ, C₁ * log (p + 2) / (p + 1 : ℝ) ^ 2 ≤ f p ∧ f p ≤ C₂ * log (p + 2) / (p + 1 : ℝ) ^ 2)
include h1 h2 hf

theorem log_two_pos (p : ℕ) : 0 < log (p + 2 : ℝ) :=
  log_pos (by linarith [(Nat.cast_nonneg p : (0:ℝ) ≤ p)])

theorem f_pos' (p : ℕ) : 0 < f p := by
  refine lt_of_lt_of_le ?_ (hf p).1
  have : 0 < log (p + 2 : ℝ) := log_pos (by linarith [(Nat.cast_nonneg p : (0:ℝ) ≤ p)])
  positivity

/-- Both pieces macroscopic. -/
theorem ratio_upper {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {p k : ℕ} (hk : k ≤ p) (hk1 : δ * p ≤ k)
    (hk2 : δ * p ≤ (p : ℝ) - k) :
    f k * f (p - k) / f p ≤ C₂ ^ 2 / (C₁ * δ ^ 4) * log (p + 2) / (p + 1) ^ 2 := by
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hkp : (k : ℝ) ≤ p := by exact_mod_cast hk
  have hL : 0 < log (p + 2 : ℝ) := log_pos (by linarith)
  have hone : ∀ j : ℕ, j ≤ p → δ * p ≤ j → f j ≤ C₂ * log (p + 2) / (δ * (p + 1)) ^ 2 := by
    intro j hj hj'
    have hjp : (j : ℝ) ≤ p := by exact_mod_cast hj
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    refine (hf j).2.trans ?_
    gcongr
    nlinarith
  have ha := hone k hk hk1
  have hb := hone (p - k) (Nat.sub_le _ _) (by rw [Nat.cast_sub hk]; exact hk2)
  have hc := (hf p).1
  have hpos : 0 < C₁ * log (p + 2) / (p + 1 : ℝ) ^ 2 := by positivity
  calc f k * f (p - k) / f p
      ≤ (C₂ * log (p + 2) / (δ * (p + 1)) ^ 2 * (C₂ * log (p + 2) / (δ * (p + 1)) ^ 2)) /
          (C₁ * log (p + 2) / (p + 1 : ℝ) ^ 2) := by
        have := f_pos' h1 h2 hf k
        have := f_pos' h1 h2 hf (p - k)
        gcongr
    _ = _ := by field_simp

/-- Small first piece. -/
theorem ratio_lower {d k : ℕ} (hd : 2 ≤ d) (hk : 2 * k ≤ d) :
    C₁ ^ 2 / (2 * C₂) * (log (k + 2) / (k + 1) ^ 2) ≤ f k * f (d - k) / f d := by
  have hkd : k ≤ d := by omega
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hk' : 2 * (k : ℝ) ≤ d := by exact_mod_cast hk
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hLk : 0 < log (k + 2 : ℝ) := log_pos (by linarith)
  have hLd : 0 < log (d + 2 : ℝ) := log_pos (by linarith)
  have hhalf : log (d + 2 : ℝ) / 2 ≤ log (d - k + 2) := by
    rw [div_le_iff₀ (by norm_num), mul_comm, ← Nat.cast_ofNat (R := ℝ), ← log_pow]
    apply log_le_log (by linarith)
    push_cast; nlinarith
  have hb : C₁ * log (d + 2) / 2 / (d + 1 : ℝ) ^ 2 ≤ f (d - k) := by
    refine le_trans ?_ (hf (d - k)).1
    rw [Nat.cast_sub hkd]
    have h0 : (0 : ℝ) < d - k + 1 := by linarith
    have hC := mul_pos h1 (lt_of_lt_of_le (half_pos hLd) hhalf)
    calc C₁ * log (d + 2) / 2 / (d + 1 : ℝ) ^ 2 = C₁ * (log (d + 2) / 2) / (d + 1 : ℝ) ^ 2 := by ring
      _ ≤ C₁ * log (d - k + 2) / (d - k + 1 : ℝ) ^ 2 := by gcongr <;> linarith
  have ha := (hf k).1
  have hc := (hf d).2
  have hpd := f_pos' h1 h2 hf d
  rw [le_div_iff₀ hpd]
  calc _ ≤ C₁ ^ 2 / (2 * C₂) * (log (k + 2) / (k + 1) ^ 2) * (C₂ * log (d + 2) / (d + 1 : ℝ) ^ 2) := by
        gcongr
    _ = (C₁ * log (k + 2) / (k + 1 : ℝ) ^ 2) * (C₁ * log (d + 2) / 2 / (d + 1 : ℝ) ^ 2) := by
        field_simp
    _ ≤ _ := by
        have := f_pos' h1 h2 hf k
        gcongr

/-- The expected number of further equal pairs near a cut. -/
theorem inner_sum_lower {d m : ℕ} (hm : 1 ≤ m) (hd : 2 * m ≤ d) :
    C₁ ^ 2 / (12 * C₂) * (log (m + 2) ^ 2 - log 3 ^ 2) ≤
      ∑ k ∈ Finset.Ico 2 (m + 1), ((k : ℝ) - 1) * (f k * f (d - k) / f d) := by
  have h := log_sum_lower m hm
  calc _ = C₁ ^ 2 / (6 * C₂) * ((log (m + 2) ^ 2 - log 3 ^ 2) / 2) := by field_simp; ring
    _ ≤ C₁ ^ 2 / (6 * C₂) * ∑ k ∈ Finset.Ico 2 (m + 1), log (k + 2) / (k + 1) := by gcongr
    _ = ∑ k ∈ Finset.Ico 2 (m + 1), C₁ ^ 2 / (6 * C₂) * (log (k + 2) / (k + 1)) := Finset.mul_sum _ _ _
    _ ≤ _ := by
      refine Finset.sum_le_sum fun k hk => ?_
      obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
      have hk1' : (2 : ℝ) ≤ k := by exact_mod_cast hk1
      have hr := ratio_lower h1 h2 hf (d := d) (k := k) (by omega) (by omega)
      have hL : 0 < log (k + 2 : ℝ) := log_pos (by linarith)
      calc C₁ ^ 2 / (6 * C₂) * (log (k + 2) / (k + 1))
          = ((k : ℝ) + 1) / 3 * (C₁ ^ 2 / (2 * C₂) * (log (k + 2) / (k + 1) ^ 2)) := by field_simp; ring
        _ ≤ ((k : ℝ) - 1) * (C₁ ^ 2 / (2 * C₂) * (log (k + 2) / (k + 1) ^ 2)) := by
          gcongr; linarith
        _ ≤ _ := by gcongr; linarith
end
end CriticalFK.P182
