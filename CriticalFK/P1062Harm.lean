import CriticalFK.P483Drift
import Mathlib.NumberTheory.Harmonic.Bounds

/-! P1062: harmonic sums. The drift of `1 / perimeter` under the critical walk, summed over the two sides,
telescopes exactly; here are the finite sums and the bound of one side. -/
noncomputable section
open Set Filter Topology
open scoped BigOperators
namespace CriticalFK.P1062

def H (n : ℕ) : ℝ := (harmonic n : ℝ)

lemma H_succ (n : ℕ) : H (n + 1) = H n + 1 / ((n : ℝ) + 1) := by
  unfold H; rw [harmonic_succ]; push_cast; rw [one_div]

lemma H_mono : Monotone H := monotone_nat_of_le_succ fun n => by
  rw [H_succ]; have : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
  linarith

lemma H_nonneg (n : ℕ) : 0 ≤ H n := by
  have := H_mono (Nat.zero_le n); simpa [H] using this

lemma H_le (n : ℕ) : H n ≤ 1 + Real.log n := harmonic_le_one_add_log n

/-- `H (n + R) - H n` decreases in `n`. -/
lemma gap_antitone (R : ℕ) : Antitone fun n => H (n + R) - H n := antitone_nat_of_succ_le fun n => by
  have h : n + 1 + R = (n + R) + 1 := by omega
  simp only [h, H_succ]
  have : 1 / (((n + R : ℕ) : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by
    apply one_div_le_one_div_of_le (by positivity); push_cast; linarith [Nat.cast_nonneg (α := ℝ) R]
  linarith

lemma gap_le (n R : ℕ) : H (n + R) - H n ≤ R / ((n : ℝ) + 1) := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [← add_assoc, H_succ]
    have : 1 / (((n + R : ℕ) : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity); push_cast; linarith [Nat.cast_nonneg (α := ℝ) R]
    push_cast at *; rw [add_div]; linarith

lemma sum_up (R x : ℕ) : ∑ i ∈ Finset.Ico 1 (x - 1), 1 / ((R : ℝ) + i) ≤ H (R + x) - H R := by
  induction x with
  | zero => simp
  | succ x ih =>
    have h0 : 0 ≤ 1 / (((R + x : ℕ) : ℝ) + 1) := by positivity
    rw [← add_assoc, H_succ]
    by_cases hx : x < 2
    · rw [Finset.Ico_eq_empty (by omega)]
      rw [Finset.Ico_eq_empty (by omega)] at ih
      linarith
    · -- shift by one: compare with the gap one step earlier
      have key : ∀ m : ℕ, ∑ i ∈ Finset.Ico 1 (m + 1), 1 / ((R : ℝ) + i) = H (R + m) - H R := by
        intro m
        induction m with
        | zero => simp
        | succ m im =>
          rw [Finset.sum_Ico_succ_top (by omega), im, ← add_assoc, H_succ]; push_cast; ring
      obtain ⟨m, rfl⟩ : ∃ m, x = m + 2 := ⟨x - 2, by omega⟩
      have e : m + 2 + 1 - 1 = (m + 1) + 1 := by omega
      rw [e, key]
      have := H_mono (show R + (m + 1) ≤ R + (m + 2) by omega)
      linarith

lemma sum_down {R x : ℕ} (hx : x ≤ R) : ∑ i ∈ Finset.Ico 1 (x - 1), 1 / ((R : ℝ) - i) ≤ H R - H (R - x) := by
  induction x with
  | zero => simp
  | succ x ih =>
    have ih := ih (by omega)
    have e : R - x = (R - (x + 1)) + 1 := by omega
    rw [e, H_succ] at ih
    have hc : ((R - (x + 1) : ℕ) : ℝ) = R - (x + 1) := by push_cast [Nat.cast_sub hx]; ring
    have hx' : (x : ℝ) + 1 ≤ R := by exact_mod_cast hx
    rw [hc] at ih
    by_cases h : x < 2
    · rw [Finset.Ico_eq_empty (by omega)]
      rw [Finset.Ico_eq_empty (by omega)] at ih
      have : 0 ≤ 1 / ((R : ℝ) - (x + 1) + 1) := one_div_nonneg.2 (by linarith)
      linarith
    · have e2 : x + 1 - 1 = (x - 1) + 1 := by omega
      rw [e2, Finset.sum_Ico_succ_top (by omega)]
      have h3 : 1 / ((R : ℝ) - ((x - 1 : ℕ) : ℝ)) ≤ 1 / ((R : ℝ) - (x + 1) + 1) := by
        apply one_div_le_one_div_of_le (by linarith)
        rw [Nat.cast_sub (by omega)]; push_cast; linarith
      linarith

/-- What a bridge which kills costs. -/
def cost (R i : ℕ) : ℝ := R / (i : ℝ) ^ 2 + 1 / i - 1 / ((R : ℝ) + i)

lemma sum_cost (R : ℕ) {s k : ℕ} (h : s ≤ k) :
    R / ((s : ℝ) + 1) - R / ((k : ℝ) + 1) + (H (s + R) - H s) - (H (k + R) - H k) ≤
      ∑ i ∈ Finset.Ico (s + 1) (k + 1), cost R i := by
  induction k, h using Nat.le_induction with
  | base => simp
  | succ k h ih =>
    rw [Finset.sum_Ico_succ_top (by omega)]
    have e : k + 1 + R = (k + R) + 1 := by omega
    rw [e, H_succ, H_succ]
    have hc : cost R (k + 1) = R / ((k : ℝ) + 1) ^ 2 + 1 / ((k : ℝ) + 1) - 1 / ((R : ℝ) + (k + 1)) := by
      unfold cost; push_cast; rfl
    rw [hc]
    push_cast
    have h1 : (R : ℝ) / (k + 1) - R / (k + 1 + 1) ≤ R / ((k : ℝ) + 1) ^ 2 := by
      have : (R : ℝ) / (k + 1) - R / (k + 1 + 1) = R / ((k + 1) * (k + 1 + 1)) := by field_simp; ring
      rw [this]
      gcongr; nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have h2 : (k : ℝ) + R + 1 = R + (k + 1) := by ring
    rw [h2]
    linarith

/-- **The balance of one side.** -/
theorem side {R x T : ℕ} (hx : x ≤ R) (hT : 1 ≤ T) (hTR : (T : ℝ) * (2 * H (2 * R) + 1) ≤ R) :
    9 / 8 * (H (R + x) - H x) - 7 / 8 * ∑ i ∈ Finset.Ico (max (x - 1) T) (16 * R + 1), cost R i ≤ -(1 / 2) := by
  have hh := H_nonneg (2 * R)
  have hT0 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hR1 : (T : ℝ) ≤ R := by nlinarith
  have hTR' : T ≤ R := by exact_mod_cast hR1
  have hR0 : (0 : ℝ) < R := by linarith
  obtain ⟨s, hs⟩ : ∃ s, max (x - 1) T = s + 1 := ⟨max (x - 1) T - 1, by omega⟩
  have hsR : s + 1 ≤ R := by omega
  rw [hs]
  have h1 := sum_cost R (s := s) (k := 16 * R) (by omega)
  have h2 := gap_le (16 * R) R
  have h3 : (R : ℝ) / (((16 * R : ℕ) : ℝ) + 1) ≤ 1 / 16 := by
    rw [div_le_iff₀ (by positivity)]; push_cast; linarith
  have h4 := gap_le s R
  have hsR' : ((s : ℝ) + 1) ≤ R := by exact_mod_cast hsR
  have h5 : 1 ≤ (R : ℝ) / (s + 1) := (one_le_div (by positivity)).2 hsR'
  rcases le_total T (x - 1) with h | h
  · have h6 : H (x + R) - H x ≤ H (s + R) - H s := gap_antitone R (show s ≤ x by omega)
    rw [add_comm x R] at h6
    linarith
  · have h6 : (s : ℝ) + 1 = T := by exact_mod_cast (show s + 1 = T by omega)
    have h7 : 2 * H (2 * R) + 1 ≤ (R : ℝ) / (s + 1) := by
      rw [h6, le_div_iff₀ (by linarith)]; linarith
    have h8 := H_mono (show R + x ≤ 2 * R by omega)
    have h9 := H_nonneg x
    have h10 : 0 ≤ H (s + R) - H s := sub_nonneg.2 (H_mono (by omega))
    linarith

end CriticalFK.P1062
