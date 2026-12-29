import CriticalFK.P980Plan
import CriticalFK.P228Original

/-! P980.Gap1: at a strict crossing of the height u the boundary of the cut child contains
the original boundary point of height u. A direct link joins the two occurrences. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped NNReal ENNReal Classical
namespace CriticalFK.P1067
open S07 P933 P980

/-- Before a strict crossing the completed contour stays above the crossed height. -/
theorem height_before {v : CornerPath} (hR : CornerRegular v) {a : S07.Side} {u : ℝ} {t : ℝ≥0}
    (hc : Crossing v a u t) {m : ℝ} (hm : 0 < m) (h0 : sidePath v a 0 = m) {s : ℝ}
    (hs : s ∈ Icc (u / m) (contourBefore v a t)) : u ≤ contourHeight v a s := by
  rcases le_or_gt s 1 with h1 | h1
  · simp only [contourHeight, h1, ite_true, h0]
    exact (div_le_iff₀ hm).1 hs.1
  obtain ⟨b1, b2, b3⟩ := P228.aperture_bounds hR hc.1
  have hE : s ≤ contourEnd v a := by linarith [hs.2]
  rw [P142.contourEnd_eq hR.2.1] at hE
  obtain ⟨r, -, hB, -, x, hx, -, he⟩ :=
    (P142.completed_canon hR a).param P142.Wc_nonneg P142.Wc_summable ⟨h1.le, hE⟩
  rw [← P142.contourBefore_eq] at hB
  rcases lt_trichotomy r t with h | h | h
  · have hv := (hc.2.2.2 r h).le
    have hl : u ≤ Function.leftLim (sidePath v a) r := by
      rcases eq_or_ne r 0 with rfl | h2
      · have := P142.sideLeft_zero (v := v) (a := a)
        rw [show Function.leftLim (sidePath v a) 0 = sidePath v a 0 from this]
        exact hv
      · exact P143.le_leftLim_of (P142.cadlag_side v a) (pos_iff_ne_zero.2 h2)
          fun y hy => (hc.2.2.2 y (hy.2.trans h)).le
    rw [he]
    nlinarith [hx.1, hx.2, mul_nonneg hx.1 (sub_nonneg.2 hv),
      mul_nonneg (sub_nonneg.2 hx.2) (sub_nonneg.2 hl)]
  · subst h
    rw [le_antisymm hs.2 hB, (P142.height_tips hR hc.1.2.1).1]
    exact hc.2.2.1.le
  · have := P228.after_lt_before (v := v) a h
    linarith [hs.2]

/-- The boundary contact on one sample. -/
theorem contact {z : S05.Split} {c : ℝ} {a : S07.Side} {u : ℝ} {w : P474.FieldInput} {t : ℝ≥0}
    (hu : 0 < u) (huz : u < coordinate a z)
    (hR : CornerRegular (P474.inputPath c w))
    (hinit : sidePath (P474.inputPath c w) a 0 = coordinate a z)
    (hE : ExactContacts (S44.branchInField w.1 c w.2))
    (hc : Crossing (P474.inputPath c w) a u t) (R : CrossingChild c a u w t) :
    R.ch.image (u - sidePath (P474.inputPath c w) a t) =
      (parentComponent w.1).point (toBool a) u := by
  have hm : 0 < coordinate a z := hu.trans huz
  have hneg : sideJump (P474.inputPath c w) a t < 0 := crossing_negative hc
  have hlow : P228.low (P474.inputPath c w) a t = sidePath (P474.inputPath c w) a t :=
    min_eq_right (hc.2.1.trans hc.2.2.1).le
  obtain ⟨b1, b2, b3⟩ := P228.aperture_bounds hR hc.1
  obtain ⟨r, hr, hH⟩ := P228.exists_label hR hc.1 (q := u - sidePath (P474.inputPath c w) a t)
    ⟨sub_pos.2 hc.2.1, by rw [abs_of_neg hneg, sideJump]; linarith [hc.2.2.1]⟩
  rw [hlow, add_sub_cancel] at hH
  have hr' : r ∈ Icc 0 (contourEnd (P474.inputPath c w) a) :=
    ⟨by linarith [hr.1], by linarith [hr.2]⟩
  -- the occurrence inside the aperture
  have hi : occurrenceImage (S44.branchInField w.1 c w.2)
      (P228.occ (P474.inputPath c w) a r hr') =
        R.ch.image (u - sidePath (P474.inputPath c w) a t) := by
    have hp : R.ch.positive = true ↔
        0 < sideJump (branchPath (S44.branchInField w.1 c w.2)) a R.ch.time := by
      rw [R.negative, R.time_eq]
      exact ⟨fun h => absurd h (by simp), fun h => (lt_asymm h hneg).elim⟩
    have := P228.aperture_image (b := S44.branchInField w.1 c w.2) (c := R.ch) (a := a) hR
      (by rw [R.time_eq]; exact hc.1) hp (by rw [R.time_eq]; exact R.selected)
      (by rw [R.time_eq]; exact hr) hr'
    rw [R.time_eq] at this
    refine this.trans ?_
    change R.ch.image (contourHeight (P474.inputPath c w) a r -
      P228.low (P474.inputPath c w) a t) = _
    rw [hH, hlow]
  -- the original occurrence
  have h1 : u / coordinate a z < 1 := (div_lt_one hm).2 huz
  have h0 : 0 < u / coordinate a z := div_pos hu hm
  have hH' : contourHeight (P474.inputPath c w) a (u / coordinate a z) = u := by
    simp only [contourHeight, h1.le, ite_true, hinit]
    exact div_mul_cancel₀ _ hm.ne'
  have hw : u / coordinate a z ∈ Icc 0 (contourEnd (P474.inputPath c w) a) :=
    ⟨h0.le, by linarith⟩
  have ho : occurrenceImage (S44.branchInField w.1 c w.2)
      (P228.occ (P474.inputPath c w) a (u / coordinate a z) hw) =
        (parentComponent w.1).point (toBool a) u := by
    simp only [occurrenceImage, P228.occ, h1.le, ite_true]
    change (parentComponent w.1).point (toBool a)
      (contourHeight (P474.inputPath c w) a (u / coordinate a z)) = _
    rw [hH']
  rw [← hi, ← ho]
  refine (hE _ _).2 (.rel _ _ (.inl ⟨rfl, hH.trans hH'.symm, fun s hs => ?_⟩))
  change contourHeight (P474.inputPath c w) a r ≤ contourHeight (P474.inputPath c w) a s
  change s ∈ Icc (min r (u / coordinate a z)) (max r (u / coordinate a z)) at hs
  have hwr : u / coordinate a z ≤ r := by linarith [hr.1]
  rw [min_eq_right hwr, max_eq_left hwr] at hs
  rcases le_total s (contourBefore (P474.inputPath c w) a t) with h5 | h5
  · rw [hH]
    exact height_before hR hc hm hinit ⟨hs.1, h5⟩
  · exact P228.aperture_anti hR hc.1 hneg h5 hs.2 hr.2.le

/-- Regularity and the initial split of the actual length path. -/
theorem ae_corner (ht : S44.Q13_transport) (h : S44.P5_3)
    {z : S05.Split} (hz : z ∈ F04.positiveQuadrant) (c : ℝ) :
    ∀ᵐ w ∂signedInputLaw z c,
      CornerRegular (P474.inputPath c w) ∧ (P474.inputPath c w).2.val 0 = z := by
  have hr : ∀ᵐ v ∂cornerLaw z, CornerRegular v ∧ v.2.val 0 = z :=
    (P149.L5_1_of.2 z hz).2.1.and ((P149.L5_1_of.2 z hz).1.2.2.1.mono fun _ h => h.1)
  rw [← (P474.cuttingLaw h hz).2.1.2.1] at hr
  have hc := ae_of_ae_map
    (measurable_branchPath.comp_aemeasurable (P474.cuttingLaw h hz).1.1) hr
  rw [← (ht.2.2 z hz c).2] at hc
  exact ae_of_ae_map (ht.2.2 z hz c).1 hc

theorem Gap1_of : P980.Gap1 := by
  intro ht h z hz c a u hu huz
  filter_upwards [ae_corner ht h hz c, P474.signed_good ht h hz c] with w hw hg t hc R
  exact contact hu huz hw.1 (by rw [sidePath, hw.2]) hg.2.2.1 hc R

end CriticalFK.P1067
