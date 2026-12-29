import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic

/-! P212: the signed distance from a line in the plane. -/
set_option autoImplicit false
noncomputable section
namespace CriticalFK.P212

/-- The signed distance from the line through `p` and `q`. -/
def side (p q z : ℂ) : ℝ := ((z.im - p.im) * (q - p).re - (z.re - p.re) * (q - p).im) / ‖q - p‖

theorem side_lip {p q : ℂ} (h : p ≠ q) (z w : ℂ) : |side p q z - side p q w| ≤ dist z w := by
  have hd : 0 < ‖q - p‖ := norm_pos_iff.2 (sub_ne_zero.2 h.symm)
  have e : side p q z - side p q w = ((z - w).im * (q - p).re - (z - w).re * (q - p).im) / ‖q - p‖ := by
    unfold side; rw [← sub_div]; simp only [Complex.sub_re, Complex.sub_im]; ring_nf
  rw [e, abs_div, abs_of_pos hd, div_le_iff₀ hd, dist_eq_norm]
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
  nlinarith [sq_nonneg ((z - w).re * (q - p).re + (z - w).im * (q - p).im)]

theorem side_ends {ε : ℝ} (hε : 0 < ε) {p q : ℂ} (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1) (hpq : ε ≤ dist p q) :
    ∃ n : ℂ, ‖n‖ = 1 ∧ ε ^ 2 / 8 ≤ side p q n ∧ side p q (-n) ≤ -(ε ^ 2 / 8) := by
  have hd : 0 < ‖q - p‖ := by rw [← dist_eq_norm, dist_comm]; linarith
  set d := ‖q - p‖ with hdd
  have hd2 : d ^ 2 = (q - p).re ^ 2 + (q - p).im ^ 2 := by
    rw [hdd, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hp2 : p.re ^ 2 + p.im ^ 2 ≤ 1 := by
    have : ‖p‖ ^ 2 ≤ 1 := by have := norm_nonneg p; nlinarith
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at this; linarith
  have hq2 : q.re ^ 2 + q.im ^ 2 ≤ 1 := by
    have : ‖q‖ ^ 2 ≤ 1 := by have := norm_nonneg q; nlinarith
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at this; linarith
  -- the coordinates of the two points
  set t : ℝ := (p.im * (q - p).re - p.re * (q - p).im) / d with ht
  set a : ℝ := (p.re * (q - p).re + p.im * (q - p).im) / d with ha
  have hεd : ε ≤ d := by rw [hdd, ← dist_eq_norm, dist_comm]; exact hpq
  have e1 : t ^ 2 + a ^ 2 = p.re ^ 2 + p.im ^ 2 := by
    rw [ht, ha, div_pow, div_pow, ← add_div, div_eq_iff (by positivity), hd2]; ring
  have e2 : t ^ 2 + (a + d) ^ 2 = q.re ^ 2 + q.im ^ 2 := by
    have : (a + d) ^ 2 = a ^ 2 + 2 * (a * d) + d ^ 2 := by ring
    rw [this, ← add_assoc, ← add_assoc, e1, ha, div_mul_cancel₀ _ hd.ne', hd2]
    simp only [Complex.sub_re, Complex.sub_im]; ring
  have h1 : t ^ 2 ≤ 1 - ε ^ 2 / 4 := by nlinarith [sq_nonneg (2 * a + d), pow_le_pow_left₀ hε.le hεd 2]
  have h2 : |t| ≤ 1 - ε ^ 2 / 8 := by
    refine abs_le_of_sq_le_sq ?_ ?_
    · nlinarith [sq_nonneg (ε ^ 2)]
    · nlinarith [sq_nonneg t]
  have h3 := abs_le.1 h2
  let n : ℂ := ⟨-(q - p).im / d, (q - p).re / d⟩
  have hs : ∀ σ : ℝ, side p q ((σ : ℂ) * n) = σ - t := by
    intro σ
    unfold side
    have hi : ((σ : ℂ) * n).im = σ * ((q - p).re / d) := by simp [n]
    have hre : ((σ : ℂ) * n).re = σ * (-(q - p).im / d) := by simp [n]
    have hk : ((q - p).re ^ 2 + (q - p).im ^ 2) / d = d := by rw [← hd2, pow_two, mul_div_assoc, div_self hd.ne', mul_one]
    rw [← hdd, ht, div_eq_iff hd.ne', sub_mul σ _ d, div_mul_cancel₀ _ hd.ne', hi, hre]
    linear_combination σ * hk
  refine ⟨n, ?_, ?_, ?_⟩
  · have : ‖n‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      show -(q - p).im / d * (-(q - p).im / d) + (q - p).re / d * ((q - p).re / d) = 1
      rw [div_mul_div_comm, div_mul_div_comm, ← add_div, div_eq_one_iff_eq (by positivity), ← pow_two d, hd2]
      ring
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
  · have := hs 1
    rw [Complex.ofReal_one, one_mul] at this
    rw [this]; linarith
  · have := hs (-1)
    rw [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul] at this
    rw [this]; linarith

end CriticalFK.P212
