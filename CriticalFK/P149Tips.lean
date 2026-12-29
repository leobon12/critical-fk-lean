import CriticalFK.P149Endpoints

/-! Positive real-time tip copies, including both ends of every aperture,
map to the same actual trunk point by the inverse-clock conventions. -/

noncomputable section
open Set
open scoped NNReal ENNReal
namespace CriticalFK.P149
open S07

theorem contourTime_of_between {v : CornerPath} {a : Side} {t : ℝ≥0} {u : ℝ}
    (hu : contourBefore v a t ≤ u) (hu' : u ≤ contourAfter v a t) :
    contourTime v a u = t := by
  have h1 : 1 ≤ u := by
    have hb := P142.one_add_le_B (s := P142.ST v)
      (P142.Wc_nonneg (v := v) (a := a)) t
    rw [P142.contourBefore_eq] at hu
    have ht : (0 : ℝ) ≤ t := t.property
    linarith
  rw [P142.contourTime_eq]
  exact P142.time_unique P142.Wc_nonneg P142.Wc_summable
    (P142.B_sInf_le P142.Wc_nonneg P142.Wc_summable h1)
    (P142.sInf_mem_times P142.Wc_nonneg P142.Wc_summable u)
    (by simpa only [P142.contourBefore_eq] using hu)
    (by simpa only [P142.contourAfter_eq] using hu')

theorem positive_tip_bounds {v : CornerPath} (h : CornerRegular v) (a : Side)
    {t : ℝ≥0} (ht : 0 < t) (htT : (t : ℝ≥0∞) < v.1) :
    1 < contourBefore v a t ∧ contourBefore v a t ≤ contourAfter v a t ∧
      contourAfter v a t < contourEnd v a := by
  rw [P142.contourBefore_eq, P142.contourAfter_eq, P142.contourEnd_eq h.2.1]
  refine ⟨?_, P142.B_le_A P142.Wc_nonneg P142.Wc_summable t,
    P142.A_lt_B P142.Wc_nonneg P142.Wc_summable ((P142.lt_life h).mp htT)⟩
  have hb := P142.one_add_le_B (s := P142.ST v)
    (P142.Wc_nonneg (v := v) (a := a)) t
  have ht' : (0 : ℝ) < t := ht
  linarith

theorem occurrenceImage_positive_tip {D : Type} (b : Branch D)
    (h : CornerRegular (branchPath b)) {t : ℝ≥0} (ht : 0 < t)
    (u : Occurrence (branchPath b)) (hu : IsTipCopy (branchPath b) t u) :
    occurrenceImage b u = b.exploration.geometry.trunk t := by
  obtain ⟨hbefore, hba, hafter⟩ := positive_tip_bounds h u.val.1 ht hu.1
  rcases hu.2 with hu | hu
  · have hi := contourTime_of_between (le_refl (contourBefore (branchPath b) u.val.1 t)) hba
    simp [occurrenceImage, hu, hbefore.not_ge, (hba.trans_lt hafter).not_ge, hi]
  · have hi := contourTime_of_between hba (le_refl (contourAfter (branchPath b) u.val.1 t))
    simp [occurrenceImage, hu, (hbefore.trans_le hba).not_ge, hafter.not_ge, hi]

theorem positive_tip_images_equal {D : Type} (b : Branch D)
    (h : CornerRegular (branchPath b)) {t : ℝ≥0} (ht : 0 < t)
    (u w : Occurrence (branchPath b))
    (hu : IsTipCopy (branchPath b) t u) (hw : IsTipCopy (branchPath b) t w) :
    occurrenceImage b u = occurrenceImage b w :=
  (occurrenceImage_positive_tip b h ht u hu).trans
    (occurrenceImage_positive_tip b h ht w hw).symm

end CriticalFK.P149
