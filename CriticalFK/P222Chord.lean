import Mathlib

/-! Chords of the unit disk: a chord whose ends lie on the two sides of the
line through `a` and `b` separates `a` from `b`. -/
noncomputable section
open Set Topology Metric
open scoped ComplexConjugate
namespace CriticalFK.P222

/-- The signed area of `z` over the directed line from `p` to `q`. -/
def side (p q z : ℂ) : ℝ := (z.im - p.im) * (q.re - p.re) - (z.re - p.re) * (q.im - p.im)

theorem continuous_side (p q : ℂ) : Continuous (side p q) := by
  unfold side; fun_prop

theorem sq_of_norm {z : ℂ} (hz : ‖z‖ = 1) : z.re ^ 2 + z.im ^ 2 = 1 := by
  have := Complex.sq_norm z; rw [hz, Complex.normSq_apply] at this; nlinarith

theorem gap_pos {p q : ℂ} (h : p ≠ q) : 0 < (q.re - p.re) ^ 2 + (q.im - p.im) ^ 2 := by
  by_contra hn
  have h1 : q.re - p.re = 0 := by nlinarith [sq_nonneg (q.re - p.re), sq_nonneg (q.im - p.im)]
  have h2 : q.im - p.im = 0 := by nlinarith [sq_nonneg (q.re - p.re), sq_nonneg (q.im - p.im)]
  exact h (Complex.ext (by linarith) (by linarith))

theorem on_line {p q z : ℂ} (h : p ≠ q) (hz : side p q z = 0) :
    ∃ s : ℝ, z.re = p.re + s * (q.re - p.re) ∧ z.im = p.im + s * (q.im - p.im) := by
  have hg := gap_pos h
  refine ⟨((z.re - p.re) * (q.re - p.re) + (z.im - p.im) * (q.im - p.im)) /
    ((q.re - p.re) ^ 2 + (q.im - p.im) ^ 2), ?_, ?_⟩
  · field_simp
    unfold side at hz
    linear_combination (-(q.im - p.im)) * hz
  · field_simp
    unfold side at hz
    linear_combination (q.re - p.re) * hz

/-- The norm on a chord. -/
theorem chord_sq {p q : ℂ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (s : ℝ) :
    (p.re + s * (q.re - p.re)) ^ 2 + (p.im + s * (q.im - p.im)) ^ 2 =
      1 - s * (1 - s) * ((q.re - p.re) ^ 2 + (q.im - p.im) ^ 2) := by
  linear_combination (1 - s) * sq_of_norm hp + s * sq_of_norm hq

theorem circle_on_line {p q z : ℂ} (h : p ≠ q) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hz : ‖z‖ = 1)
    (hl : side p q z = 0) : z = p ∨ z = q := by
  obtain ⟨s, h1, h2⟩ := on_line h hl
  have e := chord_sq hp hq s
  rw [← h1, ← h2, sq_of_norm hz] at e
  have hs : s * (1 - s) = 0 := by
    have : s * (1 - s) * ((q.re - p.re) ^ 2 + (q.im - p.im) ^ 2) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right (gap_pos h).ne'
  rcases mul_eq_zero.1 hs with hs | hs
  · left; subst hs; exact Complex.ext (by simpa using h1) (by simpa using h2)
  · right
    have : s = 1 := by linarith
    subst this; exact Complex.ext (by simpa using h1) (by simpa using h2)

theorem exists_chord {a b c d : ℂ} (hab : a ≠ b) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hc : ‖c‖ = 1) (hd : ‖d‖ = 1) (hca : 0 < side a b c) (hda : side a b d < 0) :
    ∃ g : ℂ → ℝ, Continuous g ∧ g a < 0 ∧ 0 < g b ∧
      ∀ z, ‖z‖ = 1 → g z = 0 → z = c ∨ z = d := by
  have hcd : c ≠ d := by rintro rfl; exact lt_asymm hca hda
  set t := side a b c / (side a b c - side a b d) with ht
  have hpos : 0 < side a b c - side a b d := by linarith
  have ht0 : 0 < t := div_pos hca hpos
  have ht1 : t < 1 := (div_lt_one hpos).2 (by linarith)
  have htt : t * (side a b c - side a b d) = side a b c := div_mul_cancel₀ _ hpos.ne'
  let m : ℂ := ⟨c.re + t * (d.re - c.re), c.im + t * (d.im - c.im)⟩
  have hm : side a b m = 0 := by
    have : side a b m = side a b c - t * (side a b c - side a b d) := by
      simp only [side, m]; ring
    rw [this, htt, sub_self]
  obtain ⟨s, h1, h2⟩ := on_line hab hm
  have e1 := chord_sq hc hd t
  have e2 := chord_sq ha hb s
  have hs : 0 < s * (1 - s) := by
    have h3 : m.re ^ 2 + m.im ^ 2 < 1 := by
      change (c.re + t * (d.re - c.re)) ^ 2 + (c.im + t * (d.im - c.im)) ^ 2 < 1
      rw [e1]
      have := mul_pos (mul_pos ht0 (sub_pos.2 ht1)) (gap_pos hcd)
      linarith
    rw [h1, h2, e2] at h3
    by_contra hn
    have := mul_nonneg (neg_nonneg.2 (not_lt.1 hn)) (gap_pos hab).le
    linarith
  have hs0 : 0 < s := by
    by_contra hn
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hn) (by linarith : (0:ℝ) ≤ 1 - s)
    linarith
  have hs1 : s < 1 := sub_pos.1 ((pos_iff_pos_of_mul_pos hs).1 hs0)
  have hsum : (1 - s) * side c d a + s * side c d b = 0 := by
    have : (1 - s) * side c d a + s * side c d b = side c d m := by
      simp only [side, h1, h2]; ring
    rw [this]; simp only [side, m]; ring
  have hane : side c d a ≠ 0 := fun h => by
    rcases circle_on_line hcd hc hd ha h with h | h
    · subst h; simp [side] at hca
    · subst h; simp [side] at hda
  rcases lt_or_gt_of_ne hane with h | h
  · refine ⟨side c d, continuous_side _ _, h, ?_, fun z hz h0 => circle_on_line hcd hc hd hz h0⟩
    by_contra hn
    have h3 := mul_neg_of_pos_of_neg (sub_pos.2 hs1) h
    have h4 := mul_nonpos_of_nonneg_of_nonpos hs0.le (not_lt.1 hn)
    linarith
  · refine ⟨fun z => -side c d z, (continuous_side _ _).neg, by simpa using h, ?_,
      fun z hz h0 => circle_on_line hcd hc hd hz (neg_eq_zero.1 h0)⟩
    by_contra hn
    have : 0 ≤ side c d b := by simpa using hn
    have h3 := mul_pos (sub_pos.2 hs1) h
    have h4 := mul_nonneg hs0.le this
    linarith

/-- Each of the two arcs has infinitely many points. -/
theorem arc_infinite {a b : ℂ} (hab : a ≠ b) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    (sphere (0 : ℂ) 1 ∩ {z | 0 < side a b z}).Infinite := by
  have hg := gap_pos hab
  have h1 := sq_of_norm ha
  have h2 := sq_of_norm hb
  set L := √((b.re - a.re) ^ 2 + (b.im - a.im) ^ 2) with hL
  have hL0 : 0 < L := Real.sqrt_pos.2 hg
  have hL2 : L ^ 2 = (b.re - a.re) ^ 2 + (b.im - a.im) ^ 2 := Real.sq_sqrt hg.le
  let n : ℂ := ⟨-(b.im - a.im) / L, (b.re - a.re) / L⟩
  have hn : n ∈ sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm,
      Complex.normSq_apply]
    simp only [n]
    field_simp
    linarith
  have hside : 0 < side a b n := by
    have e : side a b n = L - (a.im * b.re - a.re * b.im) := by
      simp only [side, n]
      field_simp
      linear_combination -hL2
    rw [e, sub_pos]
    refine lt_of_pow_lt_pow_left₀ 2 hL0.le ?_
    have h3 : (a.im * b.re - a.re * b.im) ^ 2 = 1 - (a.re * b.re + a.im * b.im) ^ 2 := by
      linear_combination (b.re ^ 2 + b.im ^ 2) * h1 + h2
    rw [h3, hL2]
    nlinarith
  have hperf : Preperfect (sphere (0 : ℂ) 1) :=
    (isPreconnected_sphere (by rw [Complex.rank_real_complex]; norm_num) 0 1).preperfect_of_nontrivial
      ⟨1, by simp, -1, by simp, by norm_num⟩
  have hopen : IsOpen {z | 0 < side a b z} := isOpen_lt continuous_const (continuous_side a b)
  have hacc := hperf.open_inter hopen n ⟨hside, hn⟩
  rw [inter_comm]
  exact Set.Infinite.of_accPt hacc

end CriticalFK.P222
