import CriticalFK.P162Mean
import CriticalFK.P75SpectralBounds

/-! The second truncated moment has order K log K, uniformly down to K = 0. -/
noncomputable section
open MeasureTheory Set Filter Real
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P162
open S08

lemma square_tail_envelope {w : ℕ → ℝ}
    (hw : Tendsto (fun n : ℕ => w n / (log n / (π ^ 2 * (n : ℝ) ^ 2)))
      atTop (𝓝 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (n : ℝ) ^ 2 * w n ≤ C * log (n + 2) := by
  have hl : Tendsto (fun n : ℕ => log n / log (n + 2)) atTop (𝓝 1) := by
    simpa only [inv_one, inv_div] using P75.log_shift_ratio.inv₀ one_ne_zero
  have hh := (hw.mul hl).div_const (π ^ 2)
  have hq : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * w n / log (n + 2))
      atTop (𝓝 (1 / π ^ 2)) := by
    norm_num only [mul_one] at hh
    apply hh.congr'
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    field_simp [pi_ne_zero, (log_pos hn1).ne', show (n : ℝ) ≠ 0 by linarith]
  obtain ⟨B, hB⟩ := hq.bddAbove_range
  refine ⟨max 1 B, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun n => ?_⟩
  have hn : 0 ≤ (n : ℝ) := n.cast_nonneg
  have hlp : 0 < log (n + 2) := log_pos (by linarith)
  exact (div_le_iff₀ hlp).1 ((hB (mem_range_self n)).trans (le_max_right _ _))

lemma symmetric_square_sum (w : ℤ → ℝ) (K : ℕ) :
    (∑ d ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), (d : ℝ) ^ 2 * w d) =
      ∑ n ∈ Finset.range (K + 1), (n : ℝ) ^ 2 * (w n + w (-(n : ℤ))) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Nat.cast_succ, Finset.sum_Icc_succ_eq_add_endpoints, ih,
      Finset.sum_range_succ _ (K + 1)]
    push_cast
    ring

theorem bounded_second_moment (hd : S03.U3_criticalDisk) (hs : S03.U3_smooth) :
    ∃ C : ℝ, 0 < C ∧ ∀ K : ℕ,
      (∑ d ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        (d : ℝ) ^ 2 * sideWeight S03.cStar S03.f S03.gTilde d) ≤
        C * K * log (K + 2) := by
  obtain ⟨A, hA, ha⟩ := square_tail_envelope (positive_side_tail hd hs)
  obtain ⟨B, hB, hb⟩ := square_tail_envelope (negative_side_tail hd hs)
  refine ⟨2 * (A + B), by positivity, fun K => ?_⟩
  rcases K with _ | K
  · simp
  rw [symmetric_square_sum]
  have hbnd : ∀ n ∈ Finset.range (K + 1 + 1),
      (n : ℝ) ^ 2 * (sideWeight S03.cStar S03.f S03.gTilde n +
        sideWeight S03.cStar S03.f S03.gTilde (-(n : ℤ))) ≤
          (A + B) * log ((K + 1 : ℕ) + 2) := by
    intro n hn
    have hnK : n ≤ K + 1 := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hn
    have hl : log (n + 2) ≤ log ((K + 1 : ℕ) + 2) := by
      apply log_le_log (by positivity)
      exact_mod_cast (Nat.add_le_add_right hnK 2)
    calc
      _ ≤ (A + B) * log (n + 2) := by nlinarith [ha n, hb n]
      _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)
  calc
    _ ≤ ∑ n ∈ Finset.range (K + 1 + 1), (A + B) * log ((K + 1 : ℕ) + 2) :=
      Finset.sum_le_sum hbnd
    _ = ((K : ℝ) + 2) * ((A + B) * log ((K + 1 : ℕ) + 2)) := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      ring
    _ ≤ _ := by
      have hK : 0 ≤ (K : ℝ) := K.cast_nonneg
      have hl : 0 ≤ log (((K + 1 : ℕ) : ℝ) + 2) := log_nonneg (by push_cast; linarith)
      push_cast at *
      nlinarith [mul_nonneg hK (mul_nonneg (le_of_lt (add_pos hA hB)) hl)]

theorem truncated_moments (h : S08.E5_1) (hd : S03.U3_criticalDisk)
    (hs : S03.U3_smooth) :
    ∃ C : ℝ, 0 < C ∧ ∀ K : ℕ,
      |∑ d ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        (d : ℝ) * sideWeight S03.cStar S03.f S03.gTilde d| ≤ C ∧
      (∑ d ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        (d : ℝ) ^ 2 * sideWeight S03.cStar S03.f S03.gTilde d) ≤
        C * K * log (K + 2) := by
  obtain ⟨A, hA, ha⟩ := bounded_signed_mean h hs
  obtain ⟨B, hB, hb⟩ := bounded_second_moment hd hs
  refine ⟨max A B, lt_of_lt_of_le hA (le_max_left _ _), fun K =>
    ⟨(ha K).trans (le_max_left _ _), (hb K).trans ?_⟩⟩
  have hl : 0 ≤ log (K + 2) := log_nonneg (by have := Nat.cast_nonneg (α := ℝ) K; linarith)
  gcongr
  exact le_max_right _ _

end CriticalFK.P162
