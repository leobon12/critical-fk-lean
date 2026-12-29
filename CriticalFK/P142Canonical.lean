import CriticalFK.P142Link

/-! The canonical contour of Definition 5.2: values at the tips, continuity,
zeros, and the fact that it is a presentation. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Classical
namespace CriticalFK.P142
open S07

variable {v : CornerPath} {a : Side}

lemma dur_pos (n : ℕ) : 0 < jumpDuration n := by unfold jumpDuration; positivity

lemma dur_nonneg (n : ℕ) : 0 ≤ jumpDuration n := (dur_pos n).le

lemma dur_summable : Summable jumpDuration :=
  (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (by norm_num) (by norm_num))

/-- The canonical weights. -/
abbrev Wc (v : CornerPath) (a : Side) : ℕ → ℝ := W jumpDuration v a

lemma Wc_nonneg (n : ℕ) : 0 ≤ Wc v a n := W_nonneg dur_nonneg n
lemma Wc_summable : Summable (Wc v a) := W_summable dur_nonneg dur_summable

/-- The canonical contour as a presentation. -/
def canon (v : CornerPath) : ContourPresentation := ⟨jumpDuration, contourHeight v⟩

lemma contourBefore_eq (t : ℝ≥0) : contourBefore v a t = B (Wc v a) (ST v) t :=
  before_eq (v := v) (a := a) (canon v) t

lemma contourAfter_eq (t : ℝ≥0) : contourAfter v a t = A (Wc v a) (ST v) t :=
  after_eq (v := v) (a := a) dur_nonneg dur_summable (contourHeight v) t

lemma contourEnd_eq (hv : v.1 < ⊤) : contourEnd v a = B (Wc v a) (ST v) v.1.toNNReal :=
  end_eq (a := a) hv (canon v)

/-- The generalized inverse as an attained infimum, for every path. -/
lemma contourTime_eq (u : ℝ) : contourTime v a u = sInf (times (Wc v a) (ST v) u) := by
  have hm := sInf_mem_times (s := ST v) (Wc_nonneg (v := v) (a := a)) Wc_summable u
  have : (⨅ t : {t : ℝ≥0 // u ≤ contourAfter v a t}, (t.val : ℝ≥0∞)) =
      ((sInf (times (Wc v a) (ST v) u) : ℝ≥0) : ℝ≥0∞) := by
    refine le_antisymm (iInf_le_of_le ⟨_, by rw [contourAfter_eq]; exact hm⟩ le_rfl) (le_iInf fun t => ?_)
    refine ENNReal.coe_le_coe.2 (csInf_le (OrderBot.bddBelow _) ?_)
    have := t.2
    rw [contourAfter_eq] at this
    exact this
  rw [contourTime, this, ENNReal.toNNReal_coe]

lemma contourTime_le (u : ℝ) (t : ℝ≥0) : contourTime v a u ≤ t ↔ u ≤ contourAfter v a t := by
  rw [contourTime_eq, contourAfter_eq]; exact sInf_times_le Wc_nonneg Wc_summable u t

lemma one_lt_end (h : CornerRegular v) : 1 < contourEnd v a := by
  rw [contourEnd_eq h.2.1]
  have h1 := one_add_le_B (s := ST v) (Wc_nonneg (v := v) (a := a)) v.1.toNNReal
  have h2 : (0 : ℝ) < v.1.toNNReal := life_pos h
  linarith

/-- The canonical height satisfies the completed-graph equations. -/
theorem completed_canon (h : CornerRegular v) (a : Side) :
    Completed (Wc v a) (ST v) (sidePath v a) v.1.toNNReal (contourHeight v a) := by
  intro t ht r hr
  change _ = (1 - r) * sideLeft v a t + r * sidePath v a t
  have hE := one_lt_end (a := a) h
  have hT := fun n => W_time (d := jumpDuration) (a := a) h.2.1 n
  rcases ht.eq_or_lt with rfl | ht
  · rw [A_end fun n => (hT n).imp_right And.right, ← B_end fun n => (hT n).imp_right And.right,
      ← contourEnd_eq h.2.1, sideLeft_life h, sidePath_life h,
      show (1 - r) * contourEnd v a + r * contourEnd v a = contourEnd v a by ring]
    simp [contourHeight, hE.not_ge]
  rcases eq_or_ne t 0 with rfl | htz
  · rw [A_zero fun n => (hT n).imp_right And.left, B_zero, sideLeft_zero,
      show (1 - r) * 1 + r * 1 = (1 : ℝ) by ring]
    simp only [contourHeight, le_refl, ite_true]
    ring
  have htp := pos_iff_ne_zero.2 htz
  have hBA := B_le_A (s := ST v) (Wc_nonneg (v := v) (a := a)) Wc_summable t
  obtain ⟨m1, m2⟩ := ratio_mem hBA hr
  set u := (1 - r) * B (Wc v a) (ST v) t + r * A (Wc v a) (ST v) t with hu
  have hu1 : 1 < u := by
    have h1 := one_add_le_B (s := ST v) (Wc_nonneg (v := v) (a := a)) t
    have h2 : (0 : ℝ) < t := htp
    linarith
  have hu2 : u < contourEnd v a := by
    rw [contourEnd_eq h.2.1]
    exact m2.trans_lt (A_lt_B Wc_nonneg Wc_summable ht)
  have ht' : contourTime v a u = t := by
    rw [contourTime_eq]
    exact time_unique Wc_nonneg Wc_summable (B_sInf_le Wc_nonneg Wc_summable hu1.le)
      (sInf_mem_times Wc_nonneg Wc_summable u) m1 m2
  simp only [contourHeight, hu1.not_ge, hu2.not_ge, ite_false, ht', contourBefore_eq, contourAfter_eq, m1, m2,
    true_and]
  by_cases hj : IsJump v (t, a)
  · have hlt := (jump_iff dur_pos dur_summable t).2 hj
    have hne : A (Wc v a) (ST v) t - B (Wc v a) (ST v) t ≠ 0 := (sub_pos.2 hlt).ne'
    rw [ite_eq_left hlt, jumpInterpolation, contourBefore_eq, contourAfter_eq, sideJump,
      show u - B (Wc v a) (ST v) t = r * (A (Wc v a) (ST v) t - B (Wc v a) (ST v) t) by rw [hu]; ring,
      mul_div_cancel_right₀ _ hne]
    ring
  · rw [ite_eq_right (mt (jump_iff dur_pos dur_summable t).1 hj)]
    have h4 : sideLeft v a t = sidePath v a t := by
      by_contra hc
      exact hj ⟨htp, (lt_life h).2 ht, sub_ne_zero.2 (Ne.symm hc)⟩
    rw [h4]; ring

theorem height_continuousOn (h : CornerRegular v) :
    ContinuousOn (contourHeight v a) (Icc 0 (contourEnd v a)) := by
  have h1 : ContinuousOn (contourHeight v a) (Icc 0 1) :=
    ContinuousOn.congr (f := fun u => u * sidePath v a 0) (by fun_prop) fun u hu => by
      simp [contourHeight, hu.2]
  have h2 : ContinuousOn (contourHeight v a) (Icc 1 (contourEnd v a)) := by
    rw [contourEnd_eq h.2.1]
    exact (completed_canon h a).continuousOn Wc_nonneg Wc_summable (cadlag_side v a)
  rw [← Icc_union_Icc_eq_Icc zero_le_one (one_lt_end h).le]
  exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc

lemma height_zero : contourHeight v a 0 = 0 := by simp [contourHeight]

lemma height_end (h : CornerRegular v) : contourHeight v a (contourEnd v a) = 0 := by
  simp [contourHeight, (one_lt_end (a := a) h).not_ge]

lemma height_pos (h : CornerRegular v) {u : ℝ} (hu : u ∈ Ioo 0 (contourEnd v a)) :
    0 < contourHeight v a u := by
  have h00 : 0 < sidePath v a 0 := sidePath_pos h (by simpa using h.1)
  rcases le_or_gt u 1 with c | c
  · simp only [contourHeight, c, ite_true]; exact mul_pos hu.1 h00
  have hu2 := hu.2
  rw [contourEnd_eq h.2.1] at hu2
  obtain ⟨t, ht, h1, h2, r, hr, -, he⟩ :=
    (completed_canon h a).param Wc_nonneg Wc_summable ⟨c.le, hu2.le⟩
  have htT : t < v.1.toNNReal := by
    refine lt_of_le_of_ne ht fun hc => ?_
    subst hc; linarith
  have hx := sidePath_pos (a := a) h ((lt_life h).2 htT)
  have hl : 0 < sideLeft v a t := by
    rcases eq_or_ne t 0 with rfl | htz
    · rw [sideLeft_zero]; exact h00
    · exact h.2.2.2.2.1 a t (pos_iff_ne_zero.2 htz) ((lt_life h).2 htT)
  rw [he]
  change 0 < (1 - r) * sideLeft v a t + r * sidePath v a t
  rcases hr.1.eq_or_lt with e | e
  · rw [← e]; simpa using hl
  · have := mul_pos e hx
    have := mul_nonneg (sub_nonneg.2 hr.2) hl.le
    linarith

lemma height_tips (h : CornerRegular v) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < v.1) :
    contourHeight v a (contourBefore v a t) = sideLeft v a t ∧
      contourHeight v a (contourAfter v a t) = sidePath v a t := by
  have ht' := ((lt_life h).1 ht).le
  rw [contourBefore_eq, contourAfter_eq]
  exact ⟨(completed_canon h a).at_B ht', (completed_canon h a).at_A ht'⟩

/-- The canonical contour is a presentation, so `DurationIndependence` is not void. -/
theorem canon_presents (h : CornerRegular v) : Presents v (canon v) := by
  refine ⟨dur_pos, dur_summable, fun a => ⟨height_continuousOn h, fun u hu => ?_, height_end h,
    fun t _ ht => height_tips h ht, fun t hj r hr => ?_⟩⟩
  · simp [canon, contourHeight, hu.2]
  · have := completed_canon h a t ((lt_life h).1 hj.2.1).le r hr
    rw [← contourBefore_eq, ← contourAfter_eq] at this
    exact this

end CriticalFK.P142
