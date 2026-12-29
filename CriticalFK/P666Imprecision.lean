import CriticalFK.P666Counting
import CriticalFK.S21StatementsGraph

noncomputable section
open scoped BigOperators Classical
open Real
namespace CriticalFK.P666
open S21

lemma r_antitone {s : Scales} (hR : 2 ≤ s.R) (hT : 0 < s.T) : Antitone s.r := by
  intro i j hij
  rw [r_exp _ hR, r_exp _ hR]
  have hg := (g_pos hR).le
  gcongr

lemma r_backward {s : Scales} (hR : 2 ≤ s.R) (i k : ℕ) :
    s.r k = s.r i * exp (((i : ℝ) - k) * s.g) := by
  rw [r_exp _ hR, r_exp _ hR, mul_assoc, ← exp_add]
  congr 2; ring

/-- Removing logarithmic factors only makes a backward perimeter ratio smaller. -/
lemma perimeter_backward {s : Scales} (hR : 2 ≤ s.R) (hT : 0 < s.T)
    {i k : ℕ} (hki : k ≤ i) (hi : 1 < s.r i) :
    s.P i * exp (((i : ℝ) - k) * s.g) ≤ s.P k := by
  have hlog : log (s.r i) ≤ log (s.r k) :=
    log_le_log (by linarith) (r_antitone hR hT hki)
  calc s.P i * exp (((i : ℝ) - k) * s.g)
      = (2 / π ^ 2) * s.r k * log (s.r i) := by
        rw [Scales.P, r_backward hR i k]; ring
    _ ≤ s.P k := by
      unfold Scales.P
      exact mul_le_mul_of_nonneg_left hlog (by
        have : 0 < s.r k := (lt_trans zero_lt_one hi).trans_le (r_antitone hR hT hki)
        positivity)

lemma tolerance_exp {C L : ℝ} (hC : 1 ≤ C) (D : ℕ) :
    C * (exp (sqrt L) + exp D) ≤ exp ((D : ℝ) + sqrt L + log (2 * C)) := by
  have hC0 : 0 < C := by linarith
  have h1 : exp (sqrt L) ≤ exp ((D : ℝ) + sqrt L) := by
    apply exp_le_exp.mpr; have := Nat.cast_nonneg (α := ℝ) D; linarith
  have h2 : exp (D : ℝ) ≤ exp ((D : ℝ) + sqrt L) := by
    apply exp_le_exp.mpr; linarith [sqrt_nonneg L]
  rw [exp_add, exp_log (by positivity : 0 < 2 * C)]
  nlinarith

/-- An imprecise active row has a bounded remaining logarithmic duration. -/
lemma imprecise_duration {s : Scales} (hR : 2 ≤ s.R) (hr : 1 < s.r (s.J + 1))
    {C L : ℝ} (hC : 1 ≤ C) (D i j : ℕ) (hi : i ≤ s.J) (hj : j ≤ i)
    (hw : s.P (j + 1) < rowTolerance C (s.P i) L D) :
    s.g * (i : ℝ) - ((D : ℝ) + sqrt L + log (2 * C) + s.g) ≤ s.g * j := by
  have hg := g_pos hR
  have hR0 : (0 : ℝ) < s.R := by exact_mod_cast (by omega : 0 < s.R)
  have hT : 0 < s.T := by
    have ht : 0 < s.T / (s.R : ℝ) ^ (s.J + 1) := lt_trans zero_lt_one hr
    exact (div_pos_iff_of_pos_right (pow_pos hR0 _)).1 ht
  have hri : 1 < s.r i := hr.trans_le (r_antitone hR hT (by omega))
  have hPi : 0 < s.P i := mul_pos (mul_pos (by positivity) (by linarith)) (log_pos hri)
  have hA : 0 ≤ (D : ℝ) + sqrt L + log (2 * C) := by
    have hlog : 0 ≤ log (2 * C) := log_nonneg (by linarith)
    positivity
  by_cases hji : j = i
  · subst j; nlinarith
  · have hb := perimeter_backward hR hT (show j + 1 ≤ i by omega) hri
    have he := mul_le_mul_of_nonneg_left (tolerance_exp (L := L) hC D) hPi.le
    have hlt : exp (((i : ℝ) - (j + 1)) * s.g) < exp ((D : ℝ) + sqrt L + log (2 * C)) := by
      apply (mul_lt_mul_iff_right₀ hPi).1
      dsimp [rowTolerance] at hw
      push_cast at hb
      nlinarith [hb]
    have hlog := exp_lt_exp.mp hlt
    nlinarith

/-- E11.8 follows by counting the graph's imprecise rows, including loops. -/
theorem E11_8_of : CriticalFK.S21.E11_8 := by
  intro n m D s C L hR hr hC hL hrows
  have hg := g_pos hR
  have hlog : 0 ≤ log (2 * C) := log_nonneg (by linarith)
  have hrow : ∀ e : Fin m,
      s.g * (((Finset.range (s.J + 1)).filter fun j =>
        j ≤ (D.row e).depth ∧ s.P (j + 1) < (D.row e).width).card : ℝ) ≤
      (D.row e).erasureBin + sqrt L + log (2 * C) + 2 * s.g := by
    intro e
    have h := lattice_card ((Finset.range (s.J + 1)).filter fun j =>
        j ≤ (D.row e).depth ∧ s.P (j + 1) < (D.row e).width) hg
      (A := s.g * (D.row e).depth -
        ((D.row e).erasureBin + sqrt L + log (2 * C) + s.g))
      (B := s.g * (D.row e).depth) (by
        have := Nat.cast_nonneg (α := ℝ) (D.row e).erasureBin
        linarith [sqrt_nonneg L]) ?_
    · nlinarith [h]
    · intro j hj
      obtain ⟨_, hj, hw⟩ := Finset.mem_filter.1 hj
      rw [(hrows e).2] at hw
      exact ⟨imprecise_duration hR hr hC _ _ _ (hrows e).1 hj hw,
        mul_le_mul_of_nonneg_left (by exact_mod_cast hj) hg.le⟩
  simp only [EqualityData.imprecise]
  rw [sum_filter_card, Finset.mul_sum]
  refine (Finset.sum_le_sum fun e _ => hrow e).trans_eq ?_
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

#print axioms E11_8_of
end CriticalFK.P666
