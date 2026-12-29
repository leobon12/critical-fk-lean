import CriticalFK.P187Contour

/-! P490: every inner contour coordinate has a copy of a real time above it. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P490
open S07 S09 P183

variable {Y : Type} {b : S07.Branch Y}

theorem end_before (hv : CornerRegular (branchPath b)) (a : Side) :
    contourEnd (branchPath b) a = contourBefore (branchPath b) a (branchPath b).1.toNNReal := by
  rw [P142.contourEnd_eq hv.2.1, P142.contourBefore_eq]

/-- An inner coordinate lies in the vertical interval of one real time. -/
theorem time_interval (hv : CornerRegular (branchPath b)) (a : Side) {r : ℝ} (h1 : 1 < r)
    (h2 : r < contourEnd (branchPath b) a) : ∃ t : ℝ≥0, (t : ℝ≥0∞) < (branchPath b).1 ∧
      contourBefore (branchPath b) a t ≤ r ∧ r ≤ contourAfter (branchPath b) a t := by
  set v := branchPath b
  set t := contourTime v a r with ht
  have hle : ∀ s, t ≤ s ↔ r ≤ contourAfter v a s := fun s => P142.contourTime_le r s
  have h3 := (hle t).1 le_rfl
  have h4 : contourBefore v a t ≤ r := by
    rcases eq_or_ne t 0 with h0 | h0
    · rw [h0, (no_duration_zero v a).1]; exact h1.le
    · have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 h0⟩
      refine le_of_tendsto (tendsto_after v a t) ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (not_le.1 fun h => absurd ((hle s).2 h) (not_le.2 hs)).le
  refine ⟨t, ?_, h4, h3⟩
  by_contra h5
  have h6 : v.1.toNNReal ≤ t := by simpa using ENNReal.toNNReal_mono ENNReal.coe_ne_top (not_lt.1 h5)
  rw [end_before hv a] at h2
  rcases h6.eq_or_lt with h7 | h7
  · rw [h7] at h2; linarith
  · have h8 : contourAfter v a v.1.toNNReal < r := not_le.1 fun h => absurd ((hle _).2 h) (not_le.2 h7)
    have := before_le_after v a v.1.toNNReal
    linarith

theorem coord_exists (hv : CornerRegular (branchPath b)) (a : Side) {r : ℝ} (h0 : 0 < r)
    (h2 : r < contourEnd (branchPath b) a) : ∃ (t : ℝ≥0) (p : Bool), (t : ℝ≥0∞) < (branchPath b).1 ∧
      (p = false → 0 < t) ∧ ∀ s ∈ uIcc r (stateCoordinate (branchPath b) a t p),
        contourHeight (branchPath b) a r ≤ contourHeight (branchPath b) a s := by
  rcases le_or_gt r 1 with h1 | h1
  · refine ⟨0, true, by simpa using hv.1, by simp, ?_⟩
    simp only [stateCoordinate, ite_true, (no_duration_zero _ a).2, uIcc_of_le h1]
    intro s hs
    rw [height_le_one _ a h1, height_le_one _ a hs.2]
    exact mul_le_mul_of_nonneg_right hs.1 (sidePath_nonneg hv a 0)
  obtain ⟨t, ht, h3, h4⟩ := time_interval hv a h1 h2
  set v := branchPath b
  rcases (before_le_after v a t).eq_or_lt with h5 | h5
  · refine ⟨t, true, ht, by simp, ?_⟩
    have : r = contourAfter v a t := by linarith
    simp only [stateCoordinate, ite_true, ← this, uIcc_self, mem_singleton_iff]
    rintro s rfl; exact le_rfl
  have ht0 : 0 < t := by
    refine pos_iff_ne_zero.2 fun h => ?_
    rw [h, (no_duration_zero v a).1, (no_duration_zero v a).2] at h5
    exact lt_irrefl _ h5
  have hE := after_lt_end hv.2.1 a ht
  have hb1 := before_ge v a t
  have ht0' : (0 : ℝ) < t := by exact_mod_cast ht0
  have hh : ∀ s, contourBefore v a t ≤ s → s ≤ contourAfter v a t → contourHeight v a s = sideLeft v a t +
      (s - contourBefore v a t) / (contourAfter v a t - contourBefore v a t) * sideJump v a t := by
    intro s hs hs'
    have e := time_eq v a hs hs'
    rw [contourHeight, ite_eq_right (by linarith), ite_eq_right (by linarith)]
    simp only [e]
    rw [ite_eq_left ⟨hs, hs', h5⟩]; rfl
  have hd := sub_pos.2 h5
  rcases le_total 0 (sideJump v a t) with h6 | h6
  · refine ⟨t, true, ht, by simp, ?_⟩
    simp only [stateCoordinate, ite_true, uIcc_of_le h4]
    intro s hs
    rw [hh r h3 h4, hh s (h3.trans hs.1) hs.2]
    have : (r - contourBefore v a t) / (contourAfter v a t - contourBefore v a t) ≤
        (s - contourBefore v a t) / (contourAfter v a t - contourBefore v a t) :=
      div_le_div_of_nonneg_right (by linarith [hs.1]) hd.le
    linarith [mul_le_mul_of_nonneg_right this h6]
  · refine ⟨t, false, ht, fun _ => ht0, ?_⟩
    simp only [stateCoordinate, Bool.false_eq_true, ite_false, uIcc_of_ge h3]
    intro s hs
    rw [hh r h3 h4, hh s hs.1 (hs.2.trans h4)]
    have : (s - contourBefore v a t) / (contourAfter v a t - contourBefore v a t) ≤
        (r - contourBefore v a t) / (contourAfter v a t - contourBefore v a t) :=
      div_le_div_of_nonneg_right (by linarith [hs.2]) hd.le
    linarith [mul_le_mul_of_nonpos_right this h6]

/-- The image of an occurrence, read at a copy of a real time above it. -/
theorem image_state (hb : LabelInput b) (u : Occurrence (branchPath b)) {t : ℝ≥0} {p : Bool}
    (ht : (t : ℝ≥0∞) < (branchPath b).1)
    (h : ∀ s ∈ uIcc u.val.2 (stateCoordinate (branchPath b) u.val.1 t p),
      occurrenceHeight u ≤ contourHeight (branchPath b) u.val.1 s) :
    occurrenceImage b u = Bstate b u.val.1 t p (occurrenceHeight u) := by
  obtain ⟨h1, h2⟩ := coordinate_mem hb u.val.1 p ht
  have h0 : 0 ≤ occurrenceHeight u := height_nonneg hb.1 _ u.2.1
  have hu : branchPoint b u.val.1 u.val.2 = B b u.val.1 u.val.2 (occurrenceHeight u) :=
    point_eq_B hb _ ⟨u.2.1, le_rfl, u.2.2, rfl, fun s hs => by
      obtain rfl : s = u.val.2 := le_antisymm hs.2 hs.1; exact le_rfl⟩
  have hu' : branchPoint b u.val.1 u.val.2 = occurrenceImage b u := by rw [branchPoint, dite_eq_left u.2]
  rw [← hu', hu]
  unfold Bstate
  rcases le_total u.val.2 (stateCoordinate (branchPath b) u.val.1 t p) with h3 | h3
  · exact P187.transmit hb _ u.2.1 h3 h2.le h0 (by rwa [uIcc_of_le h3] at h)
  · exact (P187.transmit hb _ (by linarith) h3 u.2.2 h0 (by rwa [uIcc_of_ge h3] at h)).symm

theorem target_height (hv : CornerRegular (branchPath b)) {u : Occurrence (branchPath b)}
    (h : IsTargetCopy (branchPath b) u) : occurrenceHeight u = 0 := by
  unfold occurrenceHeight
  rcases h with h | h
  · rw [h]; exact height_zero _ _
  · rw [h]; exact height_end hv _

theorem target_image (hb : LabelInput b) {u : Occurrence (branchPath b)} (h : IsTargetCopy (branchPath b) u) :
    occurrenceImage b u = b.parent.chart b.parent.target := by
  have hu' : branchPoint b u.val.1 u.val.2 = occurrenceImage b u := by rw [branchPoint, dite_eq_left u.2]
  rw [← hu']
  rcases h with h | h
  · rw [h]; exact point_zero hb _
  · rw [h]; exact point_end hb _

end CriticalFK.P490
