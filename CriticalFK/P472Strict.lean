import CriticalFK.P472Start
import CriticalFK.P472Links
import CriticalFK.P149AllTips
import CriticalFK.S09DefsBranchLabels

/-! P472, part 35: **strict links of one good sample** between two open places. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped ENNReal NNReal
namespace CriticalFK.P472
open S05 S44 S07 S04
open P106 (Gen)
open P114 (lab stq)

section Path
variable {v : CornerPath} {a : Side}

/-- The height inside an aperture. -/
theorem ap_height (hv : CornerRegular v) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < v.1) {x : ℝ} (h1 : contourBefore v a t < x)
    (h2 : x < contourAfter v a t) : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ r * (contourAfter v a t - contourBefore v a t) = x - contourBefore v a t ∧
      contourHeight v a x = sideLeft v a t + r * sideJump v a t := by
  have hd : 0 < contourAfter v a t - contourBefore v a t := by linarith
  set r := (x - contourBefore v a t) / (contourAfter v a t - contourBefore v a t) with hr
  have hr0 : 0 < r := div_pos (by linarith) hd
  have hr1 : r < 1 := (div_lt_one hd).2 (by linarith)
  have hrd : r * (contourAfter v a t - contourBefore v a t) = x - contourBefore v a t := div_mul_cancel₀ _ hd.ne'
  have h := P142.completed_canon hv a t ((P142.lt_life hv).1 ht).le r ⟨hr0.le, hr1.le⟩
  rw [← P142.contourBefore_eq, ← P142.contourAfter_eq,
    show (1 - r) * contourBefore v a t + r * contourAfter v a t = x by linarith] at h
  refine ⟨r, hr0, hr1, hrd, ?_⟩
  rw [h]; unfold sideJump sideLeft; ring

/-- Two places of one aperture: the height is strictly monotone. -/
theorem ap_mono (hv : CornerRegular v) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < v.1) {x y : ℝ} (h1 : contourBefore v a t < x) (hxy : x < y)
    (h2 : y < contourAfter v a t) : ∃ c : ℝ, 0 < c ∧ contourHeight v a y - contourHeight v a x = c * sideJump v a t := by
  obtain ⟨r, -, -, r1, r2⟩ := ap_height hv ht h1 (hxy.trans h2)
  obtain ⟨r', -, -, r1', r2'⟩ := ap_height hv ht (h1.trans hxy) h2
  refine ⟨r' - r, ?_, by rw [r2, r2']; ring⟩
  have hd : 0 < contourAfter v a t - contourBefore v a t := by linarith
  have : r * (contourAfter v a t - contourBefore v a t) < r' * (contourAfter v a t - contourBefore v a t) := by linarith
  linarith [lt_of_mul_lt_mul_right this hd.le]

theorem front_height {x : ℝ} (h : x ≤ 1) : contourHeight v a x = x * sidePath v a 0 := by simp [contourHeight, h]

end Path

variable {h : IGBlueprint.HField} {d : S05.MarkedD} {g : Geometry}

/-- **The image of an open place of an aperture.** -/
theorem Smp.image_ap (S : Smp h d g) {a : Side} {t : ℝ≥0} (ht : (t : ℝ≥0∞) < (branchPath (cutReadout 2 (d, g))).1) {u : ℝ}
    (h1 : contourBefore (branchPath (cutReadout 2 (d, g))) a t < u) (h2 : u < contourAfter (branchPath (cutReadout 2 (d, g))) a t) :
    ∃ n x, rawCut 2 d g n = some x ∧ (quantumClock 2 d g x.time).toNNReal = t ∧ x.side = toBool a ∧
      (x.positive = true ↔ 0 < sideJump (branchPath (cutReadout 2 (d, g))) a t) ∧
      x.perimeter = |sideJump (branchPath (cutReadout 2 (d, g))) a t| ∧
      S09.branchPoint (cutReadout 2 (d, g)) a u = (pinchChild 2 d g x).image (contourHeight (branchPath (cutReadout 2 (d, g))) a u -
        (if x.positive then sideLeft (branchPath (cutReadout 2 (d, g))) a t else sidePath (branchPath (cutReadout 2 (d, g))) a t)) := by
  set b := cutReadout 2 (d, g) with hb
  set v := branchPath b with hv
  have hj : IsJump v (t, a) := P143.jump_of_lt (h1.trans h2)
  obtain ⟨n₀, ⟨c₀, hc₀⟩, hu⟩ := S.matched.2 _ hj
  have hex : ∃ n c, b.exploration.offspring n = some c ∧ c.time = t ∧ c.side = toBool a := ⟨n₀, c₀, hc₀⟩
  have hjc : jumpComponent b t a = b.exploration.offspring (Nat.find hex) := by unfold jumpComponent; exact dite_eq_left hex
  obtain ⟨c, hc, c1, c2⟩ := Nat.find_spec hex
  set n := Nat.find hex with hn
  have hc' : (rawCut 2 d g n).map (pinchChild 2 d g) = some c := hc
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hc'
  obtain ⟨a', a1, a2, a3, a4⟩ := S.matched.1 n _ hc
  have haa : a' = a := P230.toBool_inj (a1.trans c2)
  subst haa
  rw [c1] at a3 a4
  refine ⟨n, x, hx, c1, c2, a4, a3, ?_⟩
  have hu1 : 1 < u := (before_one (v := v) (a := a') t).trans_lt h1
  have hu2 : u < contourEnd v a' := h2.trans (P183.after_lt_end S.corner.2.1 a' ht)
  have ht' : contourTime v a' u = t := P149.contourTime_of_between h1.le h2.le
  unfold S09.branchPoint
  rw [dite_eq_left ⟨by linarith, hu2.le⟩]
  unfold occurrenceImage
  dsimp only
  rw [ite_eq_right (not_le.2 hu1), ite_eq_right (not_le.2 hu2)]
  change (if contourBefore v a' (contourTime v a' u) < u ∧ u < contourAfter v a' (contourTime v a' u) then _ else _) = _
  rw [ht', ite_eq_left ⟨h1, h2⟩]
  have hjs : jumpComponent b t a' = some (pinchChild 2 d g x) := hjc.trans hc
  rw [hjs]
  rfl

/-- The image of a place of the front. -/
theorem image_front (d : S05.MarkedD) (g : Geometry) {a : Side} {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1)
    (h2 : u ≤ contourEnd (branchPath (cutReadout 2 (d, g))) a) :
    S09.branchPoint (cutReadout 2 (d, g)) a u = (parentComponent d).point (toBool a) (contourHeight (branchPath (cutReadout 2 (d, g))) a u) := by
  unfold S09.branchPoint
  rw [dite_eq_left ⟨h0, h2⟩]
  unfold occurrenceImage
  exact ite_eq_left h1

/-- **The common half of a strict link**: from a good state on, up to the negative jump which closes it. -/
theorem Full4.close (E : Full4 h d g) {a : Side} {s t : ℝ≥0} (hst : s < t) (ht : (t : ℝ≥0∞) < (branchPath (cutReadout 2 (d, g))).1)
    (F : Good4 (P114.kf 2 (stq 2 d g s))) (hrs : (pinchRun 2 d g).lengths.val s = splitAt 2 d g (completeAt 2 d g s)) {q : ℝ} (q1 : contourBefore (branchPath (cutReadout 2 (d, g))) a t < q)
    (q2 : q < contourAfter (branchPath (cutReadout 2 (d, g))) a t)
    (hx : ∀ x ∈ Ico (contourAfter (branchPath (cutReadout 2 (d, g))) a s) q,
      contourHeight (branchPath (cutReadout 2 (d, g))) a q < contourHeight (branchPath (cutReadout 2 (d, g))) a x) :
    (stq 2 d g s).point (toBool a) (contourHeight (branchPath (cutReadout 2 (d, g))) a q) = S09.branchPoint (cutReadout 2 (d, g)) a q := by
  have S := E.env.smp
  have hv := S.corner
  obtain ⟨n, x, hr, x1, x2, x3, x4, x5⟩ := S.image_ap ht q1 q2
  rw [x5]
  set v := branchPath (cutReadout 2 (d, g)) with hvd
  have hsb : contourAfter v a s < contourBefore v a t := P183.after_lt_before v a hst
  have hqE : q < contourEnd v a := q2.trans (P183.after_lt_end hv.2.1 a ht)
  obtain ⟨r, r0, r1, -, r2⟩ := ap_height hv ht q1 q2
  have hB := hx _ ⟨hsb.le, q1⟩
  rw [(P142.height_tips hv ht).1, r2] at hB
  have hneg : sideJump v a t < 0 := by
    by_contra k
    linarith [mul_nonneg r0.le (not_lt.1 k)]
  have hp : x.positive = false := by
    rw [Bool.eq_false_iff, ne_eq, x3]; exact not_lt.2 hneg.le
  have hlow : sidePath v a t < contourHeight v a q := by
    rw [r2]
    have : sidePath v a t = sideLeft v a t + sideJump v a t := by unfold sideJump; ring
    rw [this]; nlinarith
  have hH0 : 0 < contourHeight v a q := P142.height_pos hv ⟨by linarith [before_one (v := v) (a := a) t], hqE⟩
  rw [hp]
  have ha1 : 1 ≤ contourAfter v a s := (before_one (v := v) (a := a) s).trans (P183.before_le_after v a s)
  obtain ⟨z₀, hz, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hsb.le)
    ((P142.height_continuousOn hv (a := a)).mono (Icc_subset_Icc (by linarith) (by linarith : contourBefore v a t ≤ contourEnd v a)))
  have hη := hx z₀ ⟨hz.1, hz.2.trans_lt q1⟩
  set H := contourHeight v a q with hHd
  have hge : ∀ y ∈ Icc (contourAfter v a s) (contourBefore v a t), H + (contourHeight v a z₀ - H) ≤ contourHeight v a y := fun y hy => by
    have : contourHeight v a z₀ ≤ contourHeight v a y := hmin hy
    linarith
  have hlife : ∀ w : ℝ≥0, w ≤ t → (w : ℝ≥0∞) < v.1 := fun w hw => (ENNReal.coe_le_coe.2 hw).trans_lt ht
  have hprot : ∀ u ∈ Ico s t, Protected (pinchRun 2 d g).lengths (toBool a) s u H (contourHeight v a z₀ - H) := by
    intro u hu
    refine ⟨hu.1, by linarith, ?_, fun w hw => ?_⟩
    · have e : sideValue ((pinchRun 2 d g).lengths.val s) (toBool a) = sidePath v a s := P184.value_eq _ a
      rw [e, ← (P142.height_tips hv (hlife s hst.le)).2]
      exact hge _ ⟨le_rfl, hsb.le⟩
    · have e : sideValue ((pinchRun 2 d g).lengths.val w) (toBool a) = sidePath v a w := P184.value_eq _ a
      have e' : sideValue (pre (pinchRun 2 d g).lengths w) (toBool a) = sideLeft v a w := P184.pre_eq v a w
      have hwt : w < t := hw.2.trans_lt hu.2
      have hw1 := P183.after_lt_before v a hw.1
      have hw2 := P183.before_le_after v a w
      have hw3 := P183.after_lt_before v a hwt
      unfold apertureLow
      rw [e, e', ← (P142.height_tips hv (hlife w hwt.le)).2, ← (P142.height_tips hv (hlife w hwt.le)).1]
      exact le_min (hge _ ⟨hw1.le, by linarith⟩) (hge _ ⟨by linarith, hw3.le⟩)
  have hback : completeAt 2 d g t = x.time := by rw [← x1]; exact S.back_at hr
  obtain ⟨i1, i2, i3, -⟩ := P112.pinch_run S.marks S.crit.gen.tame S.crit.gen.full0 hr
  have ev : sideValue ((pinchRun 2 d g).lengths.val t) (toBool a) = sidePath v a t := P184.value_eq _ a
  have key := (E.env.run.neg_core hr ht hback hst F hrs (i := toBool a) hH0 hprot (by rw [ev]; exact hlow) (E.env.child n x hr).per
    (E.env.child n x hr).circle i1 i2 i3).1
  rw [key, ev]
  show x.chart _ = x.chart (boundaryLabel (x.disk.1.2.2 : Measure ℂ) (incomingPrime d g x) _)
  have hs : (x.side != x.positive) = toBool a := by rw [x2, hp]; cases toBool a <;> rfl
  rw [hs]
  rfl

/-- **Strict links between open places.** -/
theorem Full4.strict (E : Full4 h d g) (a : Side) {p q : ℝ} (hp : p ∈ Opn (branchPath (cutReadout 2 (d, g))) a)
    (hq : q ∈ Opn (branchPath (cutReadout 2 (d, g))) a) (p0 : 0 < p) (hpq : p < q) (hqE : q < contourEnd (branchPath (cutReadout 2 (d, g))) a)
    (e : contourHeight (branchPath (cutReadout 2 (d, g))) a p = contourHeight (branchPath (cutReadout 2 (d, g))) a q)
    (hx : ∀ x ∈ Ioo p q, contourHeight (branchPath (cutReadout 2 (d, g))) a p < contourHeight (branchPath (cutReadout 2 (d, g))) a x) :
    S09.branchPoint (cutReadout 2 (d, g)) a p = S09.branchPoint (cutReadout 2 (d, g)) a q := by
  have S := E.env.smp
  have hv := S.corner
  set v := branchPath (cutReadout 2 (d, g)) with hvd
  have hs0 : 0 < sidePath v a 0 := P142.sidePath_pos hv (by simpa using hv.1)
  rcases hq with hq | hq
  · have h1 : q < 1 := hq
    rw [front_height h1.le, front_height (hpq.trans h1).le] at e
    exact absurd (mul_right_cancel₀ hs0.ne' e) hpq.ne
  obtain ⟨⟨t, ht⟩, q1, q2⟩ := mem_iUnion.1 hq
  dsimp only at q1 q2
  have h0t : 1 ≤ contourBefore v a t := before_one t
  rcases hp with hp | hp
  · -- the front
    have h1 : p < 1 := hp
    have hz : contourAfter v a 0 = 1 := by rw [P142.contourAfter_eq, P142.A_zero fun n => (P142.W_time hv.2.1 n).imp_right And.left]
    have hz' : contourBefore v a 0 = 1 := by rw [P142.contourBefore_eq, P142.B_zero]
    have ht0 : 0 < t := by
      refine pos_iff_ne_zero.2 ?_
      rintro rfl
      rw [hz'] at q1; rw [hz] at q2; linarith
    have key := E.close ht0 ht E.env.zero E.env.raw_zero q1 q2 fun x hx' => by
      rw [← hvd, ← e]; rw [← hvd, hz] at hx'; exact hx x ⟨h1.trans_le hx'.1, hx'.2⟩
    rw [← key, image_front d g p0.le h1.le (hpq.trans hqE).le, ← hvd, e]
    refine E.start _ _ ⟨?_, ?_⟩
    · rw [← e, front_height h1.le]; positivity
    · have e1 : sideValue ((pinchRun 2 d g).lengths.val 0) (toBool a) = sidePath v a 0 := P184.value_eq _ a
      rw [e1, ← e, front_height h1.le]; nlinarith
  · -- an aperture
    obtain ⟨⟨s, hs⟩, p1, p2⟩ := mem_iUnion.1 hp
    dsimp only at p1 p2
    have hst : s < t := by
      rcases lt_trichotomy s t with k | k | k
      · exact k
      · subst k
        obtain ⟨c, c0, c1⟩ := ap_mono hv hs p1 hpq q2
        rw [e, sub_self] at c1
        have hj : IsJump v (s, a) := P143.jump_of_lt (p1.trans p2)
        rcases mul_eq_zero.1 c1.symm with k | k
        · exact absurd k c0.ne'
        · exact absurd k hj.2.2
      · linarith [P183.after_lt_before v a k]
    have hsb := P183.after_lt_before v a hst
    obtain ⟨n, x, hr, x1, x2, x3, x4, x5⟩ := S.image_ap hs p1 p2
    have hpos : 0 < sideJump v a s := by
      obtain ⟨y, y1, y2⟩ := exists_between p2
      obtain ⟨c, c0, c1⟩ := ap_mono hv hs p1 y1 y2
      have := hx y ⟨y1, by linarith⟩
      by_contra k
      nlinarith
    have hxp : x.positive = true := x3.2 hpos
    obtain ⟨r, r0, r1, -, r2⟩ := ap_height hv hs p1 p2
    have hback : completeAt 2 d g s = x.time := by rw [← x1]; exact S.back_at hr
    have F : Good4 (P114.kf 2 (stq 2 d g s)) := by unfold P114.stq; rw [hback]; exact E.env.good_cut hr
    have key := E.close hst ht F (E.env.raw_cut hr x1.symm) q1 q2 fun y hy => by
      rw [← hvd, ← e]; rw [← hvd] at hy; exact hx y ⟨p2.trans_le hy.1, hy.2⟩
    rw [← key, x5, ← hvd, hxp, ← e]
    have L := (E.label hr hxp).2 (contourHeight v a p - sideLeft v a s) (by
      rw [x4, r2, abs_of_pos hpos]; constructor <;> nlinarith)
    have ev : sideValue (splitAt 2 d g x.time) x.side = sidePath v a s := by
      rw [← hback, ← E.env.raw_cut hr x1.symm, x2]; exact P184.value_eq _ a
    rw [ev, x4, ← hvd, abs_of_pos hpos, x2] at L
    unfold P114.stq
    rw [hback, ite_eq_left rfl, ← L]
    congr 1
    unfold sideJump; ring

end CriticalFK.P472
