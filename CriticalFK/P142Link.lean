import CriticalFK.P142Enumeration
import CriticalFK.P142Continuity

/-! The clocks of Definition 5.2 as instances of the abstract clock. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Classical
namespace CriticalFK.P142
open S07

/-- Durations of the jumps of the side `a`. -/
def W (d : ℕ → ℝ) (v : CornerPath) (a : Side) (n : ℕ) : ℝ :=
  if ∃ j, jumpEnumeration v n = some j ∧ j.2 = a then d n else 0

/-- Times of the enumerated jumps. -/
def ST (v : CornerPath) (n : ℕ) : ℝ≥0 := ((jumpEnumeration v n).getD (0, .left)).1

variable {d : ℕ → ℝ} {v : CornerPath} {a : Side}

lemma W_nonneg (h : ∀ n, 0 ≤ d n) (n : ℕ) : 0 ≤ W d v a n := by unfold W; split_ifs <;> simp [h]

lemma W_summable (h : ∀ n, 0 ≤ d n) (hs : Summable d) : Summable (W d v a) :=
  hs.of_nonneg_of_le (W_nonneg h) fun n => by unfold W; split_ifs <;> simp [h]

lemma before_eq (e : ContourPresentation) (t : ℝ≥0) :
    presentationBefore v e a t = B (W e.duration v a) (ST v) t := by
  unfold presentationBefore B
  congr 1; refine tsum_congr fun n => ?_
  unfold W ST
  rcases jumpEnumeration v n with _ | ⟨r, b⟩
  · simp
  · by_cases h1 : b = a <;> by_cases h2 : r < t <;> simp [h1, h2]

lemma after_eq (h : ∀ n, 0 ≤ d n) (hs : Summable d) (g : Side → ℝ → ℝ) (t : ℝ≥0) :
    presentationAfter v ⟨d, g⟩ a t = A (W d v a) (ST v) t := by
  rw [A_eq_B_add (W_nonneg h) (W_summable h hs), ← before_eq ⟨d, g⟩]
  unfold presentationAfter
  congr 1; refine tsum_congr fun n => ?_
  unfold W ST
  rcases jumpEnumeration v n with _ | ⟨r, b⟩
  · simp
  · by_cases h1 : b = a <;> by_cases h2 : r = t <;> simp [h1, h2]

/-- Every active slot has its time strictly inside the lifetime. -/
lemma W_time (hv : v.1 < ⊤) (n : ℕ) : W d v a n = 0 ∨ (0 < ST v n ∧ ST v n < v.1.toNNReal) := by
  unfold W ST
  rcases h : jumpEnumeration v n with _ | ⟨r, b⟩
  · simp
  · right
    have := ((isJumpEnumeration.2 v).1 (r, b)).2 ⟨n, h⟩
    refine ⟨this.1, ?_⟩
    rw [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal hv.ne]
    exact this.2.1

lemma end_eq (hv : v.1 < ⊤) (e : ContourPresentation) :
    presentationEnd v e a = B (W e.duration v a) (ST v) v.1.toNNReal := by
  rw [B_end fun n => (W_time hv n).imp_right And.right]; rfl

lemma jump_iff (h : ∀ n, 0 < d n) (hs : Summable d) (t : ℝ≥0) :
    B (W d v a) (ST v) t < A (W d v a) (ST v) t ↔ IsJump v (t, a) := by
  rw [B_lt_A_iff (W_nonneg fun n => (h n).le) (W_summable (fun n => (h n).le) hs),
    (isJumpEnumeration.2 v).1]
  refine exists_congr fun n => ?_
  unfold W ST
  rcases jumpEnumeration v n with _ | ⟨r, b⟩
  · simp
  · by_cases h1 : b = a <;> by_cases h2 : r = t <;> simp [h1, h2, h]

lemma sideLeft_zero : sideLeft v a 0 = sidePath v a 0 :=
  leftLim_eq_of_eq_bot _ (show 𝓝[<] (0 : ℝ≥0) = ⊥ by simp)

lemma life_pos (h : CornerRegular v) : 0 < v.1.toNNReal := ENNReal.toNNReal_pos h.1.ne' h.2.1.ne

lemma lt_life (h : CornerRegular v) {t : ℝ≥0} : (t : ℝ≥0∞) < v.1 ↔ t < v.1.toNNReal := by
  rw [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal h.2.1.ne]

lemma sidePath_pos (h : CornerRegular v) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < v.1) : 0 < sidePath v a t := by
  have := h.2.2.2.1 t ht
  cases a
  · exact this.1
  · exact this.2

lemma sidePath_life (h : CornerRegular v) : sidePath v a v.1.toNNReal = 0 := by
  have := h.2.2.2.2.2.1 v.1.toNNReal (by rw [ENNReal.coe_toNNReal h.2.1.ne])
  unfold sidePath; rw [this]; cases a <;> rfl

/-- The left limit at the lifetime is zero on each side. -/
lemma sideLeft_life (h : CornerRegular v) : sideLeft v a v.1.toNNReal = 0 := by
  have hn : (𝓝[<] v.1.toNNReal).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, life_pos h⟩
  refine leftLim_eq_of_tendsto (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h.2.2.1 ?_ ?_)
  · filter_upwards [self_mem_nhdsWithin] with t ht using (sidePath_pos h ((lt_life h).2 ht)).le
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have := h.2.2.2.1 t ((lt_life h).2 ht)
    cases a
    · exact le_add_of_nonneg_right this.2.le
    · exact le_add_of_nonneg_left this.1.le

/-- A presentation satisfies the completed-graph equations at all times up to
the lifetime, both ends included. -/
theorem completed_of_presents (h : CornerRegular v) {e : ContourPresentation} (he : Presents v e) (a : Side) :
    Completed (W e.duration v a) (ST v) (sidePath v a) v.1.toNNReal (e.height a) := by
  obtain ⟨hp, hs, he⟩ := he
  obtain ⟨-, h01, hend, htip, hlin⟩ := he a
  have h0 := fun n => (hp n).le
  have hA := fun t => after_eq (v := v) (a := a) h0 hs e.height t
  intro t ht r hr
  change _ = (1 - r) * sideLeft v a t + r * sidePath v a t
  rcases ht.eq_or_lt with rfl | ht
  · rw [A_end fun n => (W_time h.2.1 n).imp_right And.right,
      ← B_end fun n => (W_time h.2.1 n).imp_right And.right, ← end_eq h.2.1, sideLeft_life h, sidePath_life h,
      show (1 - r) * presentationEnd v e a + r * presentationEnd v e a = presentationEnd v e a by ring, hend]
    ring
  rcases eq_or_ne t 0 with rfl | htz
  · rw [A_zero fun n => (W_time h.2.1 n).imp_right And.left, B_zero, sideLeft_zero,
      show (1 - r) * 1 + r * 1 = (1 : ℝ) by ring, h01 1 (by simp)]
    ring
  have htp := pos_iff_ne_zero.2 htz
  by_cases hj : IsJump v (t, a)
  · have := hlin t hj r hr
    rw [before_eq] at this
    rw [← this, ← hA]
  · have hle := le_antisymm (not_lt.1 (mt (jump_iff hp hs t).1 hj)) (B_le_A (W_nonneg h0) (W_summable h0 hs) t)
    have h3 := htip t htp ((lt_life h).2 ht)
    have h4 : sideLeft v a t = sidePath v a t := by
      by_contra hc
      exact hj ⟨htp, (lt_life h).2 ht, sub_ne_zero.2 (Ne.symm hc)⟩
    rw [hle, show (1 - r) * B (W e.duration v a) (ST v) t + r * B (W e.duration v a) (ST v) t =
      B (W e.duration v a) (ST v) t by ring, ← before_eq, h3.1, h4]
    ring

end CriticalFK.P142
