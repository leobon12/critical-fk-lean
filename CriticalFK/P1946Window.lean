import CriticalFK.S48DefsFan

/-! P1946: numbers only. The running minimum of a side at the time of a pinch, and the window of positions which are left. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal
namespace CriticalFK.P1946

/-- The two running minima: lowest value on the times up to s, then on the times strictly between, together before s'. -/
theorem glb_before {p : ℝ≥0 → ℝ} {s s' : ℝ≥0} (hs : s < s') {x y : ℝ} (h1 : IsGLB (p '' Iic s) x) (h2 : IsGLB (p '' Ico s s') y) :
    IsGLB (p '' Iio s') (min x y) := by
  have e : p '' Iio s' = p '' Iic s ∪ p '' Ico s s' := by
    rw [← image_union]
    congr 1
    ext t
    simp only [mem_Iio, mem_union, mem_Iic, mem_Ico]
    constructor
    · intro h; rcases le_total t s with h1 | h1
      · exact .inl h1
      · exact .inr ⟨h1, h⟩
    · rintro (h | h)
      · exact h.trans_lt hs
      · exact h.2
  rw [e]
  exact h1.union h2

theorem glb_upto {p : ℝ≥0 → ℝ} {s : ℝ≥0} {x : ℝ} (h1 : IsGLB (p '' Iio s) x) : IsGLB (p '' Iic s) (min x (p s)) := by
  have e : p '' Iic s = p '' Iio s ∪ {p s} := by
    rw [← Iio_union_right, image_union, image_singleton]
  rw [e]
  exact h1.union isGLB_singleton

theorem glb_csInf {p : ℝ≥0 → ℝ} {I : Set ℝ≥0} (hI : I.Nonempty) {x : ℝ} (h : IsGLB (p '' I) x) : sInf (p '' I) = x := h.csInf_eq (hI.image p)

/-- A shifted path. -/
theorem glb_shift {p q : ℝ≥0 → ℝ} {I : Set ℝ≥0} {x c : ℝ} (h : IsGLB (p '' I) x) (e : ∀ t ∈ I, q t = p t + c) : IsGLB (q '' I) (x + c) := by
  constructor
  · rintro _ ⟨t, ht, rfl⟩
    rw [e t ht]; exact add_le_add_left (h.1 (mem_image_of_mem _ ht)) c
  · intro y hy
    have : y - c ≤ x := h.2 (by
      rintro _ ⟨t, ht, rfl⟩
      have := hy (mem_image_of_mem q ht)
      rw [e t ht] at this; linarith)
    linarith

/-- The fractional part of a difference of two positions in (0,1). -/
theorem fract_sub {x y : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (hy : y ∈ Ioo (0:ℝ) 1) : (x ≤ y → Int.fract (y - x) = y - x) ∧ (y < x → Int.fract (y - x) = y - x + 1) := by
  constructor
  · intro h; exact Int.fract_eq_self.2 ⟨by linarith, by linarith [hx.1, hy.2]⟩
  · intro h
    rw [← Int.fract_add_one]
    exact Int.fract_eq_self.2 ⟨by linarith [hx.2, hy.1], by linarith⟩

/-- **The rule of `K13.Visit.spot`.** L is the length of the whole rim, (lo,hi) the window, g the position of the goal, x that of the target; a and b the
two sides at the start, o the origin (left side = L (g - o)). -/
theorem spot_rule {L lo hi g x o a : ℝ} (hL : 0 < L) (h0 : 0 ≤ lo) (h1 : hi ≤ 1) (hg : g ∈ Ioo lo hi) (hx : x ∈ Ioo (0:ℝ) 1) (ha : a = L * (g - o)) :
    (if L * Int.fract (x - g) < L * (hi - g) then some (a + L * Int.fract (x - g))
      else if L * Int.fract (g - x) < L * (g - lo) then some (a - L * Int.fract (g - x)) else none) =
      if x ∈ Ioo lo hi then some (L * (x - o)) else none := by
  have hg' : g ∈ Ioo (0:ℝ) 1 := ⟨h0.trans_lt hg.1, hg.2.trans_le h1⟩
  obtain ⟨f1, f2⟩ := fract_sub hg' hx
  obtain ⟨f3, f4⟩ := fract_sub hx hg'
  simp only [mul_lt_mul_iff_right₀ hL]
  rcases le_or_gt g x with h | h
  · rw [f1 h]
    by_cases hh : x < hi
    · rw [ite_eq_left (by linarith), ite_eq_left ⟨by linarith [hg.1], hh⟩, ha]; congr 1; ring
    · rw [ite_eq_right (by linarith), ite_eq_right (fun k : x ∈ Ioo lo hi => hh k.2), ite_eq_right]
      rcases h.eq_or_lt with rfl | h'
      · exact absurd hg.2 hh
      · rw [f4 h']; linarith [hx.2]
  · rw [f2 h, ite_eq_right (by linarith [hx.1]), f3 h.le]
    by_cases hh : lo < x
    · rw [ite_eq_left (by linarith), ite_eq_left ⟨hh, by linarith [hg.2]⟩, ha]; congr 1; ring
    · rw [ite_eq_right (by linarith), ite_eq_right (fun k : x ∈ Ioo lo hi => hh k.1)]

/-- Targets on the piece of a right jump: value v after it, lowest value w before it, both counted from the goal. -/
theorem stays_right {L lo hi g x v w : ℝ} (hL : 0 < L) (h0 : 0 ≤ lo) (h1 : hi ≤ 1) (hg : g ∈ Ioo lo hi) (hx : x ∈ Ioo (0:ℝ) 1) (hv : 0 ≤ v) :
    (L * v < L * Int.fract (x - g) ∧ L * Int.fract (x - g) < min (L * (hi - g)) (L * w)) ↔ x ∈ Ioo (max lo (g + v)) (min hi (g + w)) := by
  have hg' : g ∈ Ioo (0:ℝ) 1 := ⟨h0.trans_lt hg.1, hg.2.trans_le h1⟩
  obtain ⟨f1, f2⟩ := fract_sub hg' hx
  rw [lt_min_iff]
  simp only [mul_lt_mul_iff_right₀ hL, mem_Ioo, max_lt_iff, lt_min_iff]
  rcases le_or_gt g x with h | h
  · rw [f1 h]
    constructor
    · rintro ⟨a, b, c⟩; exact ⟨⟨by linarith [hg.1], by linarith⟩, by linarith, by linarith⟩
    · rintro ⟨⟨a, b⟩, c, d⟩; exact ⟨by linarith, by linarith, by linarith⟩
  · rw [f2 h]
    constructor
    · rintro ⟨a, b, c⟩; linarith [hx.1]
    · rintro ⟨⟨a, b⟩, c, d⟩; linarith

theorem stays_left {L lo hi g x v w : ℝ} (hL : 0 < L) (h0 : 0 ≤ lo) (h1 : hi ≤ 1) (hg : g ∈ Ioo lo hi) (hx : x ∈ Ioo (0:ℝ) 1) (hv : 0 ≤ v) :
    (L * v < L * Int.fract (g - x) ∧ L * Int.fract (g - x) < min (L * (g - lo)) (L * w)) ↔ x ∈ Ioo (max lo (g - w)) (min hi (g - v)) := by
  have hg' : g ∈ Ioo (0:ℝ) 1 := ⟨h0.trans_lt hg.1, hg.2.trans_le h1⟩
  obtain ⟨f1, f2⟩ := fract_sub hx hg'
  rw [lt_min_iff]
  simp only [mul_lt_mul_iff_right₀ hL, mem_Ioo, max_lt_iff, lt_min_iff]
  rcases le_or_gt x g with h | h
  · rw [f1 h]
    constructor
    · rintro ⟨a, b, c⟩; exact ⟨⟨by linarith, by linarith⟩, by linarith [hg.2], by linarith⟩
    · rintro ⟨⟨a, b⟩, c, d⟩; exact ⟨by linarith, by linarith, by linarith⟩
  · rw [f2 h]
    constructor
    · rintro ⟨a, b, c⟩; linarith [hx.2]
    · rintro ⟨⟨a, b⟩, c, d⟩; linarith

/-- Least index: `sInf` of a set of numbers is `P652.firstIndex`. -/
theorem least_index {p : ℕ → Prop} [DecidablePred p] (h : ∃ j, p j) : sInf {j | p j} = Nat.find h := by
  rw [Nat.sInf_def (show {j | p j}.Nonempty from h)]
  congr!

end CriticalFK.P1946
