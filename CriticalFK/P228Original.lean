import CriticalFK.P228Avoid
import CriticalFK.P228Parent
import CriticalFK.P228Dip

/-! U6.birthAttachments, geometry: which original boundary points lie on the boundary of
a negative child. They are linked, on the same side, below the running minimum. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P228
open S07

variable {p : CutSample} {z : ℝ × ℝ}

/-- A good sample together with its marked parent and the start of its length path. -/
structure Start (p : CutSample) (z : ℝ × ℝ) : Prop extends Good p where
  parent : Parent p.1 z
  init : ∀ a, sidePath (branchPath (cutReadout 2 p)) a 0 = coordinate a z
  dips : DipsAtStart (branchPath (cutReadout 2 p))

lemma height_init (hS : Start p z) (a : Side) {r : ℝ} (hr : r ≤ 1) :
    contourHeight (branchPath (cutReadout 2 p)) a r = r * coordinate a z := by
  simp [contourHeight, hr, hS.init a]

/-- The original occurrence of height h. -/
lemma orig (hS : Start p z) (a : Side) {h : ℝ} (hh : h ∈ Ioo 0 (coordinate a z)) :
    ∃ w : Occurrence (branchPath (cutReadout 2 p)), w.val.1 = a ∧ w.val.2 = h / coordinate a z ∧
      0 < w.val.2 ∧ w.val.2 < 1 ∧ occurrenceHeight w = h ∧
      occurrenceImage (cutReadout 2 p) w = (parentComponent p.1).point (toBool a) h := by
  have hz := hS.parent.coordinate_pos a
  have h1 : h / coordinate a z < 1 := (div_lt_one hz).2 hh.2
  have h0 : 0 < h / coordinate a z := div_pos hh.1 hz
  have hE := P142.one_lt_end (a := a) hS.regular
  have hH : contourHeight (branchPath (cutReadout 2 p)) a (h / coordinate a z) = h := by
    rw [height_init hS a h1.le, div_mul_cancel₀ _ hz.ne']
  refine ⟨occ _ a (h / coordinate a z) ⟨h0.le, by linarith⟩, rfl, rfl, h0, h1, hH, ?_⟩
  simp only [occurrenceImage, occ, h1.le, ite_true]
  rw [hH]; rfl

/-- Heights decrease along a negative aperture. -/
lemma aperture_anti {v : CornerPath} (hv : CornerRegular v) {a : Side} {T : ℝ≥0}
    (hj : IsJump v (T, a)) (hn : sideJump v a T < 0) {s r : ℝ}
    (hs : contourBefore v a T ≤ s) (hsr : s ≤ r) (hr : r ≤ contourAfter v a T) :
    contourHeight v a r ≤ contourHeight v a s := by
  have hB := before_lt_after hj
  have hd : 0 < contourAfter v a T - contourBefore v a T := sub_pos.2 hB
  have key : ∀ y ∈ Icc (contourBefore v a T) (contourAfter v a T), contourHeight v a y =
      sideLeft v a T + (y - contourBefore v a T) / (contourAfter v a T - contourBefore v a T) *
        sideJump v a T := by
    intro y hy
    set x := (y - contourBefore v a T) / (contourAfter v a T - contourBefore v a T)
    have e : y = (1 - x) * contourBefore v a T + x * contourAfter v a T := by
      simp only [x]; field_simp; ring
    have hx : x ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (by linarith [hy.1]) hd.le,
      (div_le_one hd).2 (by linarith [hy.2])⟩
    conv_lhs => rw [e]
    rw [height_param hv hj.2.1 hx]; unfold sideJump; ring
  rw [key r ⟨hs.trans hsr, hr⟩, key s ⟨hs, hsr.trans hr⟩]
  have : (s - contourBefore v a T) / (contourAfter v a T - contourBefore v a T) ≤
      (r - contourBefore v a T) / (contourAfter v a T - contourBefore v a T) := by gcongr
  nlinarith

/-- Heights of the original points of side a which are still untouched at the time T. -/
def Untouched (v : CornerPath) (a : Side) (T : ℝ≥0) (m h : ℝ) : Prop :=
  ∀ s ∈ Icc (h / m) (contourBefore v a T), h ≤ contourHeight v a s

/-- The contacts between a negative aperture and the original boundary. -/
theorem image_eq_point_iff (hS : Start p z) {k : ℕ} {c : S05.PinchDisk S05.D}
    (hk : (cutReadout 2 p).exploration.offspring k = some c) (hneg : c.positive = false)
    {a : Side} (hj : IsJump (branchPath (cutReadout 2 p)) (c.time, a))
    (hper : c.perimeter = |sideJump (branchPath (cutReadout 2 p)) a c.time|)
    (hp : c.positive = true ↔ 0 < sideJump (branchPath (cutReadout 2 p)) a c.time)
    (hc : jumpComponent (cutReadout 2 p) c.time a = some c)
    {q : ℝ} (hq : q ∈ Ioo 0 c.perimeter) {a' : Side} {h : ℝ} (hh : h ∈ Ioo 0 (coordinate a' z)) :
    c.image q = (parentComponent p.1).point (toBool a') h ↔
      a' = a ∧ h = sidePath (branchPath (cutReadout 2 p)) a c.time + q ∧
        Untouched (branchPath (cutReadout 2 p)) a c.time (coordinate a z) h := by
  set v := branchPath (cutReadout 2 p)
  have hR := hS.regular
  have hn : sideJump v a c.time < 0 := by
    refine lt_of_le_of_ne (not_lt.1 fun h' => ?_) hj.2.2
    rw [hp.2 h'] at hneg; exact absurd hneg (by simp)
  have hlow : low v a c.time = sidePath v a c.time := by
    rw [low, min_eq_right]; unfold sideJump at hn; linarith
  obtain ⟨b1, b2, b3⟩ := aperture_bounds hR hj
  obtain ⟨r, hr, hH⟩ := exists_label hR hj (q := q) ⟨hq.1, hper ▸ hq.2⟩
  have hr' : r ∈ Icc 0 (contourEnd v a) := ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hi := aperture_image hR hj hp hc hr hr'
  rw [hH, add_sub_cancel_left] at hi
  rw [hlow] at hH
  obtain ⟨w, w1, w2, w3, w4, w5, w6⟩ := orig hS a' hh
  set u : Occurrence v := occ v a r hr'
  have huH : occurrenceHeight u = sidePath v a c.time + q := hH
  have hupos : 0 < occurrenceHeight u := P142.height_pos (a := a) (u := r) hR
    ⟨by linarith [hr.1], by linarith [hr.2]⟩
  rw [← hi, ← w6, hS.exact_contacts u w]
  have hbt : ∀ t, contourBefore v a t ≤ contourAfter v a t := fun t => by
    rw [P142.contourBefore_eq, P142.contourAfter_eq]
    exact P142.B_le_A P142.Wc_nonneg P142.Wc_summable t
  constructor
  · intro hcon
    have hd : DirectLink v u w := by
      rcases P144.contact_short hR hS.polarity.1 hcon with hd | ⟨x, y, h1, h2, h3⟩
      · exact hd
      rcases h2 with ⟨t, hx, hy⟩ | ⟨hx, -⟩
      · refine P144.direct_trans h1 (P144.direct_trans ?_ h3)
        refine hS.polarity.2.2 t x u y w hx hy (P144.direct_symm h1) h3 ?_ ?_ ?_ ?_
        · rintro ⟨-, h4⟩
          change r = contourBefore v a t ∨ r = contourAfter v a t at h4
          have := hbt t
          rcases lt_trichotomy t c.time with h5 | rfl | h5
          · have := after_lt_before (v := v) a h5
            rcases h4 with h4 | h4 <;> linarith [hr.1]
          · rcases h4 with h4 | h4 <;> linarith [hr.1, hr.2]
          · have := after_lt_before (v := v) a h5
            rcases h4 with h4 | h4 <;> linarith [hr.2]
        · intro h4
          change r = 0 ∨ r = contourEnd v a at h4
          rcases h4 with h4 | h4 <;> linarith [hr.1, hr.2]
        · rintro ⟨-, h4⟩
          have h6 := P142.one_add_le_B (s := P142.ST v) (P142.Wc_nonneg (v := v) (a := w.val.1)) t
          rw [← P142.contourBefore_eq] at h6
          have h7 : (0 : ℝ) ≤ t := t.2
          have h8 : contourBefore v w.val.1 t ≤ contourAfter v w.val.1 t := by
            rw [P142.contourBefore_eq, P142.contourAfter_eq]
            exact P142.B_le_A P142.Wc_nonneg P142.Wc_summable t
          rcases h4 with h4 | h4 <;> linarith
        · rintro (h4 | h4)
          · linarith
          · have := P142.one_lt_end (a := w.val.1) hR; linarith
      · have := P144.target_height hR hx
        linarith [h1.2.1]
    have e1 : a' = a := w1.symm.trans hd.1.symm
    subst e1
    refine ⟨rfl, ?_, fun s hs => ?_⟩
    · rw [← w5, ← hd.2.1, huH]
    · have hl := hd.2.2 s
      rw [hd.2.1, w5] at hl
      refine hl ⟨(min_le_right _ _).trans (w2 ▸ hs.1), (hs.2.trans hr.1.le).trans (le_max_left _ _)⟩
  · rintro ⟨rfl, e2, hU⟩
    refine .rel _ _ (.inl ⟨w1.symm, by rw [huH, w5, e2], fun s hs => ?_⟩)
    rw [huH, ← e2]
    change s ∈ Icc (min r w.val.2) (max r w.val.2) at hs
    change h ≤ contourHeight v a' s
    have hwr : w.val.2 ≤ r := by linarith [hr.1]
    rw [min_eq_right hwr, max_eq_left hwr] at hs
    rcases le_total s (contourBefore v a' c.time) with h5 | h5
    · exact hU s ⟨w2 ▸ hs.1, h5⟩
    · rw [e2, ← hH]
      exact aperture_anti hR hj hn h5 hs.2 hr.2.le

/-- The untouched heights do not reach the source label. -/
theorem not_untouched_top (hS : Start p z) {a : Side} {T : ℝ≥0} {m : ℝ}
    (hT : 0 < T) (hTl : (T : ℝ≥0∞) < (branchPath (cutReadout 2 p)).1) (hm : m < coordinate a z)
    (hm0 : 0 < m) :
    ¬ ∀ h ∈ Ioo m (coordinate a z),
      Untouched (branchPath (cutReadout 2 p)) a T (coordinate a z) h := by
  intro H
  set v := branchPath (cutReadout 2 p)
  obtain ⟨t, htT, hlt⟩ := hS.dips a T hT
  rw [hS.init a] at hlt
  have hpos : 0 < coordinate a z := hS.parent.coordinate_pos a
  obtain ⟨h, h1, h2⟩ := exists_between (max_lt hm hlt)
  have htip := (P142.height_tips (a := a) hS.regular ((ENNReal.coe_lt_coe.2 htT).trans hTl)).2
  have hA := after_lt_before (v := v) a htT
  have hA1 : 1 ≤ contourAfter v a t := by
    have h6 := P142.one_add_le_B (s := P142.ST v) (P142.Wc_nonneg (v := v) (a := a)) t
    have h8 := P142.B_le_A (s := P142.ST v) (P142.Wc_nonneg (v := v) (a := a)) P142.Wc_summable t
    rw [← P142.contourAfter_eq] at h8
    have h7 : (0 : ℝ) ≤ t := t.2
    linarith
  have := H h ⟨(le_max_left _ _).trans_lt h1, h2⟩ (contourAfter v a t)
    ⟨((div_lt_one hpos).2 h2).le.trans hA1, hA.le⟩
  rw [htip] at this
  exact absurd ((le_max_right m _).trans_lt h1) (not_lt.2 this)

/-- Untouched heights are closed downwards. -/
lemma Untouched.mono (hS : Start p z) {a : Side} {T : ℝ≥0} {h h' : ℝ} (hh : h' ≤ h)
    (hz : h < coordinate a z)
    (H : Untouched (branchPath (cutReadout 2 p)) a T (coordinate a z) h) :
    Untouched (branchPath (cutReadout 2 p)) a T (coordinate a z) h' := by
  intro s hs
  have hpos := hS.parent.coordinate_pos a
  rcases le_total (h / coordinate a z) s with h1 | h1
  · exact hh.trans (H s ⟨h1, hs.2⟩)
  · rw [height_init hS a (h1.trans ((div_lt_one hpos).2 hz).le)]
    exact (div_le_iff₀ hpos).1 hs.1

end CriticalFK.P228
