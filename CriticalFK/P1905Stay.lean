import CriticalFK.P1905Circle

/-! P1905, part 2: **one branch, lengths and geometry.** A point of the circle whose height is jumped over at a negative jump, and not before, lies on the
boundary of the disk which is cut off, and the trunk does not visit it; and the points of the circle on this boundary have such heights. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal
namespace CriticalFK.P1905
open K13 S04 S05 S07 P472

section path
variable {v : CornerPath} {a : S07.Side}

theorem left_zero (v : CornerPath) (a : S07.Side) : sideLeft v a 0 = sidePath v a 0 := by
  refine leftLim_eq_of_eq_bot _ ?_
  rw [show Iio (0 : ℝ≥0) = ∅ from Iio_bot, nhdsWithin_empty]

/-- The lowest height before t. -/
def low (v : CornerPath) (a : S07.Side) (t : ℝ≥0) : ℝ := sInf (sidePath v a '' Iio t)

theorem low_le (hv : CornerRegular v) {s t : ℝ≥0} (hst : s < t) : low v a t ≤ sidePath v a s :=
  csInf_le ⟨0, by rintro _ ⟨r, -, rfl⟩; exact P183.sidePath_nonneg hv a r⟩ ⟨s, hst, rfl⟩

theorem low_left (hv : CornerRegular v) {s t : ℝ≥0} (hst : s ≤ t) (ht : 0 < t) : low v a t ≤ sideLeft v a s := by
  rcases eq_or_ne s 0 with rfl | hs
  · rw [left_zero]; exact low_le hv ht
  · have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 hs⟩
    exact ge_of_tendsto (P183.tendsto_sideLeft v a s) (eventually_nhdsWithin_of_forall fun r hr => low_le hv (lt_of_lt_of_le hr hst))

theorem open_ap {t : ℝ≥0} (hj : IsJump v (t, a)) : contourBefore v a t < contourAfter v a t := by
  rw [P142.contourBefore_eq, P142.contourAfter_eq]
  exact (P142.jump_iff P142.dur_pos P142.dur_summable t).2 hj

/-- Before the jump the contour is not lower than its lowest tip. -/
theorem before_high (hv : CornerRegular v) {t : ℝ≥0} (hj : IsJump v (t, a)) (hn : sideJump v a t < 0) {c : ℝ} (h1 : c < low v a t) {w : ℝ}
    (hw : w ∈ Icc (contourBefore v a t) (contourAfter v a t)) (e : contourHeight v a w = c) {u : ℝ} (hu : c ≤ u * sidePath v a 0) :
    ∀ r ∈ Icc u w, c ≤ contourHeight v a r := by
  intro r hr
  have hL0 := P183.sidePath_pos hv a (t := 0) (by simpa using hv.1)
  rcases le_or_gt r 1 with h | h
  · rw [front_height h]; exact hu.trans (mul_le_mul_of_nonneg_right hr.1 hL0.le)
  have hE := P183.after_lt_end hv.2.1 a hj.2.1
  obtain ⟨s, hs, s1, s2⟩ := time_of hv h.le (hr.2.trans_lt (hw.2.trans_lt hE))
  have hst : s ≤ t := by
    by_contra k
    linarith [P183.after_lt_before v a (not_le.1 k), hr.2, hw.2]
  rcases hst.eq_or_lt with rfl | hst
  · obtain ⟨x, hx, x1, x2⟩ := ap_coord hv hs (open_ap hj) ⟨s1, s2⟩
    obtain ⟨x', hx', x1', x2'⟩ := ap_coord hv hs (open_ap hj) hw
    have hd := sub_pos.2 (open_ap hj)
    have : x ≤ x' := le_of_mul_le_mul_right (by rw [x1, x1']; linarith [hr.2]) hd
    rw [← e, x2, x2']; nlinarith
  · have p1 := low_le (a := a) hv hst
    have p2 := low_left (a := a) hv hst.le hj.1
    rcases (s1.trans s2).eq_or_lt with k | k
    · have : r = contourAfter v a s := le_antisymm s2 (k ▸ s1)
      rw [this, (P142.height_tips hv hs).2]; linarith
    · obtain ⟨x, hx, -, x2⟩ := ap_coord hv hs k ⟨s1, s2⟩
      rw [x2, show sideJump v a s = sidePath v a s - sideLeft v a s from rfl]
      nlinarith [mul_nonneg hx.1 (sub_nonneg.2 p1), mul_nonneg (sub_nonneg.2 hx.2) (sub_nonneg.2 p2)]

end path

variable {H : IGBlueprint.HField} {d : S05.MarkedD} {g : Geometry}

/-- The disk of one jump, as in `Full4.child_full`, is the jump component. -/
theorem child_at (E : Full4 H d g) {t : ℝ≥0} {a : S07.Side} (hj : IsJump (branchPath (cutReadout 2 (d, g))) (t, a)) {c : PinchDisk S05.D}
    (hc : jumpComponent (cutReadout 2 (d, g)) t a = some c) :
    ∃ n x, ∃ q : ℝ → ℝ, rawCut 2 d g n = some x ∧ c = pinchChild 2 d g x ∧
      BijOn q (Icc (contourBefore (branchPath (cutReadout 2 (d, g))) a t) (contourAfter (branchPath (cutReadout 2 (d, g))) a t)) (Icc 0 x.perimeter) ∧
      ∀ u ∈ Icc (contourBefore (branchPath (cutReadout 2 (d, g))) a t) (contourAfter (branchPath (cutReadout 2 (d, g))) a t),
        S09.branchPoint (cutReadout 2 (d, g)) a u = (pinchChild 2 d g x).image (q u) := by
  have S := E.env.smp
  obtain ⟨n, x, q, hx, x1, -, x3, -, x5⟩ := E.child_full hj.2.1 (open_ap hj)
  obtain ⟨m, h1, h2, -⟩ := P229.component_mem hc
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 (show (rawCut 2 d g m).map (pinchChild 2 d g) = some c from h1)
  have e : quantumClock 2 d g x.time = quantumClock 2 d g y.time :=
    (S.coe _).symm.trans ((congrArg NNReal.toReal (x1.trans h2.symm)).trans (S.coe _))
  obtain rfl := S.one hx hy e
  obtain rfl : x = y := Option.some.inj (hx.symm.trans hy)
  exact ⟨n, x, q, hx, rfl, x3, x5⟩

/-- The points of the boundary of a child. -/
theorem child_rim (E : Full4 H d g) {n : ℕ} {x : PinchDisk S05.D} (hx : rawCut 2 d g n = some x) :
    (∀ q, (pinchChild 2 d g x).image q ∈ closure ((pinchChild 2 d g x).chart '' ball 0 1)) ∧
    ∀ z ∈ closure ((pinchChild 2 d g x).chart '' ball 0 1), ‖z‖ = 1 → ∃ q ∈ Icc 0 x.perimeter, (pinchChild 2 d g x).image q = z := by
  have C := E.env.child_cht hx
  have k1 : incomingPrime d g x ∈ boundaryCircle := (P112.pinch_run E.env.smp.marks E.env.smp.crit.gen.tame E.env.smp.crit.gen.full0 hx).2.2.1
  have D := E.env.child n x hx
  have e : (pinchChild 2 d g x).chart '' ball 0 1 = bornRegion d g (rationalPoint n) := C.bij.image_eq
  rw [e, ← C.img]
  refine ⟨fun q => ⟨_, mem_closedBall_zero_iff.2 (le_of_eq (P91.label_mem _ k1 _)), rfl⟩, ?_⟩
  rintro z ⟨w, hw, rfl⟩ hz
  have hw1 : ‖w‖ = 1 := by
    refine le_antisymm (mem_closedBall_zero_iff.1 hw) (not_lt.1 fun k => ?_)
    have h1 := (P100.raw_iff.1 hx).1.sub (C.bij.mapsTo (mem_ball_zero_iff.2 k))
    have h2 : ‖x.chart w‖ < 1 := mem_ball_zero_iff.1 h1
    exact absurd hz h2.ne
  obtain ⟨q, hq, h1⟩ := run_all D.per D.circle k1 (x.side != x.positive) hw1
  exact ⟨q, hq, congrArg x.chart h1⟩

/-- **The front.** The point with the height c on the side a. -/
theorem front_at (E : Full4 H d g) (a : S07.Side) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    S09.branchPoint (cutReadout 2 (d, g)) a u =
      lab (d.1.1.2.2 : Measure ℂ) ((d.1.1.2.2 : Measure ℂ) univ).toReal d.2 a (u * sidePath (branchPath (cutReadout 2 (d, g))) a 0) := by
  rw [front_label d g E.env.smp.corner hu]
  cases a <;> rfl

theorem side_lt (E : Full4 H d g) (a : S07.Side) :
    0 < sidePath (branchPath (cutReadout 2 (d, g))) a 0 ∧ sidePath (branchPath (cutReadout 2 (d, g))) a 0 < ((d.1.1.2.2 : Measure ℂ) univ).toReal := by
  have hv := E.env.smp.corner
  have h1 := fun b => P183.sidePath_pos hv b (t := 0) (by simpa using hv.1)
  refine ⟨h1 a, ?_⟩
  rw [E.parent_sum]
  cases a
  · linarith [h1 .right]
  · linarith [h1 .left]

/-- **A height which is jumped over at t, and not before**: the point is on the boundary of the disk, and off the trunk. -/
theorem on_rim (E : Full4 H d g) (hP : Polarity (branchPath (cutReadout 2 (d, g)))) {t : ℝ≥0} {a : S07.Side}
    (hj : IsJump (branchPath (cutReadout 2 (d, g))) (t, a)) (hn : ¬ 0 < sideJump (branchPath (cutReadout 2 (d, g))) a t) {c : PinchDisk S05.D}
    (hc : jumpComponent (cutReadout 2 (d, g)) t a = some c) {z : ℂ} (hz : ‖z‖ = 1) (hne : z ≠ d.2)
    (h1 : sidePath (branchPath (cutReadout 2 (d, g))) a t < hgt (d.1.1.2.2 : Measure ℂ) d.2 a z)
    (h2 : hgt (d.1.1.2.2 : Measure ℂ) d.2 a z < low (branchPath (cutReadout 2 (d, g))) a t) :
    z ∈ closure (c.chart '' ball 0 1) ∧ ∀ s : ℝ≥0, (s : ℝ≥0∞) < (branchPath (cutReadout 2 (d, g))).1 → completedTrunk (cutReadout 2 (d, g)) s ≠ z := by
  have S := E.env.smp
  have hv := S.corner
  have hX := E.exact hP
  obtain ⟨hM, hA⟩ := E.parent_circle
  obtain ⟨n, x, q, hx, rfl, q1, q2⟩ := child_at E hj hc
  have hR := child_rim E hx
  obtain ⟨p1, p2⟩ := lab_hgt hM hA S.marks.2.1 a hz hne
  obtain ⟨l1, l2⟩ := side_lt E a
  have hF := fun (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) => front_at E a hu
  have hT := fun (s : ℝ≥0) (u : Occurrence (branchPath (cutReadout 2 (d, g)))) => E.tip_val (t := s) (u := u)
  have hD := fun (r₁ r₂ : ℝ) => E.direct hP.1 (a := a) (r₁ := r₁) (r₂ := r₂)
  set b := cutReadout 2 (d, g) with hb
  set v := branchPath b with hvd
  set M := ((d.1.1.2.2 : Measure ℂ) univ).toReal with hMd
  set c := hgt (d.1.1.2.2 : Measure ℂ) d.2 a z with hcd
  have hneg : sideJump v a t < 0 := lt_of_le_of_ne (not_lt.1 hn) hj.2.2
  have hE := P183.after_lt_end hv.2.1 a hj.2.1
  have hB1 := before_one (v := v) (a := a) t
  have hBA := open_ap hj
  have hc0 : c < sidePath v a 0 := h2.trans_le (low_le hv hj.1)
  set u := c / sidePath v a 0 with hu
  have hu0 : 0 < u := div_pos p1.1 l1
  have hu1 : u < 1 := (div_lt_one l1).2 hc0
  have huc : u * sidePath v a 0 = c := div_mul_cancel₀ _ l1.ne'
  have hz' : S09.branchPoint b a u = z := by rw [hF u ⟨hu0.le, hu1.le⟩, huc, p2]
  have hhu : contourHeight v a u = c := by rw [front_height hu1.le, huc]
  obtain ⟨t1, t2⟩ := P142.height_tips hv (a := a) hj.2.1
  obtain ⟨w, hw, hwc⟩ : ∃ w ∈ Icc (contourBefore v a t) (contourAfter v a t), contourHeight v a w = c := by
    refine intermediate_value_Icc' hBA.le ((P142.height_continuousOn hv (a := a)).mono (Icc_subset_Icc (by linarith) hE.le)) ?_
    rw [t1, t2]; exact ⟨h1.le, h2.le.trans (low_left hv le_rfl hj.1)⟩
  have hhigh := before_high hv hj hneg h2 hw hwc huc.ge
  constructor
  · have k := hD u w hu0.le (by linarith [hw.1]) (hw.2.trans hE.le) (hhu.trans hwc.symm) (by rw [hhu]; exact hhigh)
    rw [hz', q2 w hw] at k
    rw [k]; exact hR.1 _
  · intro s hs he
    have hsE := P183.after_lt_end hv.2.1 a hs
    have hs1 := before_one (v := v) (a := a) s
    have hs2 := P183.before_le_after v a s
    have h01 := P142.one_lt_end (a := a) hv
    let U : Occurrence v := ⟨(a, u), hu0.le, by show u ≤ _; linarith⟩
    let W : Occurrence v := ⟨(a, contourAfter v a s), by show (0 : ℝ) ≤ _; linarith, hsE.le⟩
    have hWt : IsTipCopy v s W := ⟨hs, Or.inr rfl⟩
    have hUW : occurrenceImage b U = occurrenceImage b W := by
      rw [point_occ, point_occ, hT s W hWt, he]; exact hz'
    have hcon := (hX U W).1 hUW
    obtain ⟨p, hp, hpl⟩ := ((P183.contact_invariant hv (fun a => P142.height_continuousOn hv) hP.1 hcon).2.1 s).2 ⟨W, hWt, P183.link_refl W⟩
    obtain ⟨⟨a', r⟩, hr0, hrE⟩ := p
    obtain ⟨g1, g2, g3⟩ := hpl
    obtain rfl : a' = a := g1
    have g2' : contourHeight v a' r = c := g2.trans hhu
    have g3' : ∀ y ∈ Icc (min r u) (max r u), contourHeight v a' r ≤ contourHeight v a' y := g3
    have g4 : r = contourBefore v a' s ∨ r = contourAfter v a' s := hp.2
    obtain ⟨m1, m2⟩ := P142.height_tips hv (a := a') hs
    have hur : u ≤ r := by rcases g4 with k | k <;> linarith
    rcases lt_trichotomy s t with k | k | k
    · have n1 := low_le (a := a') hv k
      have n2 := low_left (a := a') hv k.le hj.1
      rcases g4 with e | e <;> rw [e] at g2' <;> linarith
    · subst k
      rcases g4 with e | e
      · rw [e, m1] at g2'; linarith [low_left (a := a') hv (le_refl s) hj.1]
      · rw [e, m2] at g2'; linarith
    · have := P183.after_lt_before v a' k
      have h5 := g3' (contourAfter v a' t) ⟨(min_le_right _ _).trans (by linarith), le_trans (by rcases g4 with e | e <;> linarith) (le_max_left _ _)⟩
      rw [g2', t2] at h5; linarith

/-- **The heights of the points of the circle on the boundary of a negative disk**, off the trunk. -/
theorem rim_height (E : Full4 H d g) (hP : Polarity (branchPath (cutReadout 2 (d, g)))) {t : ℝ≥0} {a : S07.Side}
    (hj : IsJump (branchPath (cutReadout 2 (d, g))) (t, a)) (hn : ¬ 0 < sideJump (branchPath (cutReadout 2 (d, g))) a t) {c : PinchDisk S05.D}
    (hc : jumpComponent (cutReadout 2 (d, g)) t a = some c) {z : ℂ} (hz : ‖z‖ = 1) (hne : z ≠ d.2) (hzc : z ∈ closure (c.chart '' ball 0 1))
    (hoff : ∀ s : ℝ≥0, (s : ℝ≥0∞) < (branchPath (cutReadout 2 (d, g))).1 → completedTrunk (cutReadout 2 (d, g)) s ≠ z) :
    sidePath (branchPath (cutReadout 2 (d, g))) a t ≤ hgt (d.1.1.2.2 : Measure ℂ) d.2 a z ∧
      ∀ s < t, hgt (d.1.1.2.2 : Measure ℂ) d.2 a z ≤ sidePath (branchPath (cutReadout 2 (d, g))) a s := by
  have S := E.env.smp
  have hv := S.corner
  have hX := E.exact hP
  obtain ⟨hM, hA⟩ := E.parent_circle
  obtain ⟨n, x, q, hx, rfl, q1, q2⟩ := child_at E hj hc
  obtain ⟨y, hy, ey⟩ := (child_rim E hx).2 z hzc hz
  obtain ⟨w, hw, rfl⟩ := q1.surjOn hy
  have hzw := (q2 w hw).trans ey
  have hs0 := fun b => (side_lt E b).1
  obtain ⟨i, u, hu, eu⟩ := fork_all (hs0 .left) (hs0 .right) E.parent_sum hA S.marks.2.1 hz
  obtain ⟨a', rfl⟩ : ∃ a', S07.toBool a' = i := by cases i <;> [exact ⟨.left, rfl⟩; exact ⟨.right, rfl⟩]
  rw [← front_label d g hv hu] at eu
  have l2 := (side_lt E a').2
  have l1 := hs0 a'
  have hF := front_at E a' hu
  have hT := fun (s : ℝ≥0) (u : Occurrence (branchPath (cutReadout 2 (d, g)))) => E.tip_val (t := s) (u := u)
  have hC := E.contact hP.1
  set b := cutReadout 2 (d, g) with hb
  set v := branchPath b with hvd
  set M := ((d.1.1.2.2 : Measure ℂ) univ).toReal with hMd
  have hneg : sideJump v a t < 0 := lt_of_le_of_ne (not_lt.1 hn) hj.2.2
  have hE := P183.after_lt_end hv.2.1 a hj.2.1
  have hB1 := before_one (v := v) (a := a) t
  have h01 := P142.one_lt_end (a := a') hv
  have hu0 : 0 < u := by
    refine lt_of_le_of_ne hu.1 fun k => hne ?_
    rw [← eu, hF, ← k, zero_mul]
    exact label_int _ _ (by cases a' <;> simp)
  let U : Occurrence v := ⟨(a', u), hu.1, by show u ≤ _; linarith [hu.2]⟩
  let W : Occurrence v := ⟨(a, w), by show (0 : ℝ) ≤ w; linarith [hw.1], hw.2.trans hE.le⟩
  have hUW : occurrenceImage b U = occurrenceImage b W := by
    rw [point_occ, point_occ]; exact eu.trans hzw.symm
  have hUh : occurrenceHeight U = u * sidePath v a' 0 := front_height hu.2
  rcases (P183.contact_invariant hv (fun a => P142.height_continuousOn hv) hP.1 ((hX U W).1 hUW)).2.2 with k | k | ⟨s, ⟨p, hp, hpl⟩, -⟩
  · obtain ⟨g1, g2, g3⟩ := k
    obtain rfl : a' = a := g1
    have hh : hgt (d.1.1.2.2 : Measure ℂ) d.2 a' z = u * sidePath v a' 0 := by
      rw [← eu, hF]
      exact hgt_lab hM hA S.marks.2.1 a' ⟨mul_pos hu0 l1, by nlinarith [hu.2]⟩
    have g2' : u * sidePath v a' 0 = contourHeight v a' w := hUh.symm.trans g2
    have g3' : ∀ y ∈ Icc (min u w) (max u w), occurrenceHeight U ≤ contourHeight v a' y := g3
    rw [hh]
    constructor
    · obtain ⟨r, hr, -, e⟩ := ap_coord hv hj.2.1 (open_ap hj) hw
      rw [g2', e]
      have : sidePath v a' t = sideLeft v a' t + sideJump v a' t := by unfold sideJump; ring
      rw [this]; nlinarith [hr.1, hr.2]
    · intro s hs
      have hs' : (s : ℝ≥0∞) < v.1 := (ENNReal.coe_lt_coe.2 hs).trans hj.2.1
      have k1 := P183.after_lt_before v a' hs
      have k2 := before_one (v := v) (a := a') s
      have k3 := P183.before_le_after v a' s
      have := g3' (contourAfter v a' s) ⟨(min_le_left _ _).trans (by linarith [hu.2]), le_trans (by linarith [hw.1]) (le_max_right _ _)⟩
      rwa [hUh, (P142.height_tips hv hs').2] at this
  · exact absurd (hUh.symm.trans k.1) (mul_pos hu0 l1).ne'
  · refine absurd ?_ (hoff s hp.1)
    rw [← hT s p hp, ← point_occ]
    refine (hC p U (Relation.EqvGen.rel _ _ (Or.inl hpl))).trans ?_
    rw [point_occ]; exact eu

end CriticalFK.P1905
