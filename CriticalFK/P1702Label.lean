import CriticalFK.P1702Limit
import CriticalFK.P1378Rim
import CriticalFK.P1480Side
import CriticalFK.P489Aper
import CriticalFK.P490Coord
import CriticalFK.P149Endpoints

/-! P1702: boundary labels in the limit fan. If a part of the rim of a birth is still on the rim of a later cell, then the labels of this part are
points of the later cell, at the place which the rim says. -/
noncomputable section
open Set MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1702
open S48 S07 S09 P654

section step
variable {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω} {ω : Ω}

/-- Up to a time the contour stays above the lowest height, from the front on. -/
theorem contour_above {β : CriticalBranch} (hv : CornerRegular (branchPath β)) {a : Side} {t : ℝ≥0} (ht0 : 0 < t)
    (ht : (t : ℝ≥0∞) < (branchPath β).1) (hj : contourBefore (branchPath β) a t < contourAfter (branchPath β) a t) {h : ℝ}
    (hh : h ≤ lowest (branchPath β) a t) {r : ℝ} (h1 : 1 < r) (h2 : r ≤ contourBefore (branchPath β) a t) :
    h ≤ contourHeight (branchPath β) a r := by
  set v := branchPath β
  have hnn : ∀ a t, 0 ≤ sidePath v a t := P183.sidePath_nonneg hv
  have hlow : ∀ s < t, lowest v a t ≤ sidePath v a s := fun s hs =>
    csInf_le ⟨0, by rintro _ ⟨s, -, rfl⟩; exact hnn a s⟩ ⟨s, hs, rfl⟩
  have hleft : ∀ s ≤ t, 0 < s → lowest v a t ≤ sideLeft v a s := fun s hs h0 =>
    P143.le_leftLim_of (P142.cadlag_side v a) h0 fun y hy => hlow y (hy.2.trans_le hs)
  have hE := P183.after_lt_end hv.2.1 a ht
  obtain ⟨s, hs, h3, h4⟩ := P490.time_interval hv a h1 (h2.trans_lt (hj.trans hE))
  have h0 : 0 < s := by
    refine pos_iff_ne_zero.2 fun h => ?_
    rw [h, (P183.no_duration_zero v a).2] at h4
    linarith
  have hst : s ≤ t := by
    by_contra hn
    have := P183.after_lt_before v a (not_le.1 hn)
    linarith
  rcases hst.eq_or_lt with rfl | hst
  · obtain rfl : r = contourBefore v a s := le_antisymm h2 h3
    have e := P228.height_param hv (a := a) hs (r := 0) ⟨le_rfl, zero_le_one⟩
    simp only [sub_zero, one_mul, zero_mul, add_zero] at e
    rw [e]; exact hh.trans (hleft s le_rfl h0)
  · obtain ⟨θ, hθ, rfl⟩ : ∃ θ ∈ Icc (0 : ℝ) 1, r = (1 - θ) * contourBefore v a s + θ * contourAfter v a s := by
      rcases (P183.before_le_after v a s).eq_or_lt with h5 | h5
      · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by linarith⟩
      · refine ⟨(r - contourBefore v a s) / (contourAfter v a s - contourBefore v a s),
          ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩, ?_⟩
        have : contourAfter v a s - contourBefore v a s ≠ 0 := by linarith
        field_simp; ring
    rw [P228.height_param hv hs hθ]
    have k1 := hh.trans (hleft s hst.le h0)
    have k2 := hh.trans (hlow s hst)
    nlinarith [hθ.1, hθ.2]

/-- The place of the height `h` of a side on the piece which a jump at time `t` cuts off below, from its root. -/
def kidSeat (v : CornerPath) (a : Side) (t : ℝ≥0) (h : ℝ) : ℝ :=
  match a with | .left => -((h - sidePath v .left t) / |sideJump v .left t|) | .right => (h - sidePath v .right t) / |sideJump v .right t|

/-- **One step.** A label of the disk between the heights which a negative jump cuts off is the label of the piece at its place. -/
theorem step_label (hS : StepGeometry (T.step ω)) {n : ℕ} {t : ℝ≥0} {a : Side} (hn : jumpEnumeration (T.path ω) n = some (t, a))
    (hneg : sideJump (T.path ω) a t < 0) {h : ℝ} (h1 : sidePath (T.path ω) a t < h) (h2 : h < lowest (T.path ω) a t) :
    (T.disk ω).label (P1378.seat (T.path ω) a h) = T.map ω n ((T.disk (T.shift n ω)).label (kidSeat (T.path ω) a t h)) := by
  have hb : LabelInput (T.branch ω) := hS.2.2.1
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (hS.2.2.2.2.2.2.2.2.1 n (by
    change (jumpEnumeration (T.path ω) n).isSome; rw [hn]; rfl))
  obtain ⟨a', h3, hJ⟩ := P489.exists_isJ hS hc
  have h4 := Option.some.inj (hn.symm.trans h3)
  simp only [Prod.mk.injEq] at h4
  obtain ⟨rfl, rfl⟩ := h4
  have hnp : c.positive = false := by
    by_contra hp
    have := hJ.pos.1 (by simpa using hp)
    exact absurd this (not_lt.2 hneg.le)
  have hv : CornerRegular (branchPath (T.branch ω)) := hb.1
  have hnn : ∀ a t, 0 ≤ sidePath (T.path ω) a t := P183.sidePath_nonneg hv
  have ht0 : 0 < c.time := hJ.jump.1
  have hl0 : lowest (T.path ω) a c.time ≤ sidePath (T.path ω) a 0 :=
    csInf_le ⟨0, by rintro _ ⟨s, -, rfl⟩; exact hnn a s⟩ ⟨0, ht0, rfl⟩
  have hll : lowest (T.path ω) a c.time ≤ sideLeft (T.path ω) a c.time :=
    P143.le_leftLim_of (P142.cadlag_side _ a) ht0 fun y hy =>
      csInf_le ⟨0, by rintro _ ⟨s, -, rfl⟩; exact hnn a s⟩ ⟨y, hy.2, rfl⟩
  have hh0 : 0 < h := (hnn a c.time).trans_lt h1
  have hs0 : 0 < sidePath (T.path ω) a 0 := hh0.trans (h2.trans_le hl0)
  obtain ⟨b1, b2, b3⟩ := P228.aperture_bounds hv hJ.jump
  have hbt : contourBefore (T.path ω) a c.time < contourAfter (T.path ω) a c.time := b2
  have hE := P183.after_lt_end hv.2.1 a hJ.jump.2.1
  set r0 := h / sidePath (T.path ω) a 0
  have hr0 : 0 ≤ r0 := div_nonneg hh0.le hs0.le
  have hr1 : r0 ≤ 1 := (div_le_one hs0).2 (h2.le.trans hl0)
  have hr : r0 * sidePath (T.path ω) a 0 = h := div_mul_cancel₀ _ hs0.ne'
  have hb1 := P183.before_ge (T.path ω) a c.time
  have hr2 : r0 ≤ contourBefore (T.path ω) a c.time := by have := c.time.2; linarith
  -- the point in the front and the point of the piece
  have e1 := P489.state_neg hb hJ hnp h1.le (h2.le.trans hll)
  have e2 : S09.B (T.branch ω) a r0 h = Bstate (T.branch ω) a c.time false h := by
    unfold Bstate stateCoordinate
    rw [ite_eq_right (by simp)]
    refine P187.transmit hb a hr0 hr2 (hbt.trans hE).le hh0.le fun r hr' => ?_
    rcases le_or_gt r 1 with h5 | h5
    · rw [P183.height_le_one _ a h5]
      change h ≤ r * sidePath (T.path ω) a 0
      rw [← hr]
      exact mul_le_mul_of_nonneg_right hr'.1 hs0.le
    · exact contour_above hv ht0 hJ.jump.2.1 hbt h2.le h5 hr'.2
  have e3 : S09.B (T.branch ω) a r0 h = (T.branch ω).parent.point (S07.toBool a) h := by
    have hh' : contourHeight (branchPath (T.branch ω)) a r0 = h := by rw [P183.height_le_one _ a hr1]; exact hr
    rw [← P183.point_eq_B hb a (r := r0) ⟨hr0, le_rfl, (hr2.trans (hbt.trans hE).le), hh', fun s hs => ?_⟩,
      P183.point_le_one hb a hr0 hr1, hh']
    rw [le_antisymm hs.2 hs.1, hh']
  -- the front is read from the root
  obtain ⟨x, hx, hpar, hroot⟩ := hS.2.1
  have hreg : RegularDisk (T.disk ω) := hS.1
  have hpt : ∀ (a : Side) (q : ℝ), (T.branch ω).parent.point (S07.toBool a) q =
      S04.boundaryLabel (T.disk ω).length x (if S07.toBool a then q else -q) := by
    intro a q
    have hp : (T.branch ω).parent = parentComponent ((T.disk ω).1, x) := hpar
    rw [hp]
    have hu : (((T.disk ω).1.1.2.2 univ : ℝ≥0) : ℝ) = 1 := by
      change ((((T.disk ω).length univ).toNNReal : ℝ≥0) : ℝ) = 1
      rw [hreg.2.1.2.1]; simp
    simp only [S05.Component.point, parentComponent, id, hu, div_one]
    rfl
  have hroot' : (T.disk ω).1.2 = S04.boundaryLabel (T.disk ω).length x (-sidePath (T.path ω) .left 0) := by
    have h5 := hb.2.2.1 .left
    rw [hpt] at h5
    exact hroot.symm.trans h5
  have hx' : x ∈ S04.boundaryCircle := mem_sphere_zero_iff_norm.1 hx
  have hlab : ∀ p : ℝ, (T.disk ω).label p = S04.boundaryLabel (T.disk ω).length x (-sidePath (T.path ω) .left 0 + p) := fun p => by
    unfold LoopDisk.label
    rw [hroot', P114.label_add one_pos hreg.2.1 hx']
  have e4 : (T.disk ω).label (P1378.seat (T.path ω) a h) = (T.branch ω).parent.point (S07.toBool a) h := by
    rw [hlab, hpt]
    cases a
    · change _ = S04.boundaryLabel (T.disk ω).length x (-h)
      congr 1; change _ + (_ - h) = _; ring
    · change _ = S04.boundaryLabel (T.disk ω).length x h
      congr 1; change _ + (_ + h) = _; ring
  rw [e4, ← e3, e2, e1]
  -- the piece
  have hP := (hS.2.2.2.2.2.2.2.2.2.1 n c hc).2.2.2.1
  obtain ⟨n1, -⟩ := hJ.neg hnp
  have hp0 := hJ.jordan.1
  have hper : |sideJump (T.path ω) a c.time| = c.perimeter := hJ.per.symm
  have hcs : c.side = S07.toBool a := hJ.side.symm
  set s := (h - sidePath (T.path ω) a c.time) / c.perimeter
  have hs : s ∈ Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (by linarith) hp0.le, (div_le_one hp0).2 ?_⟩
    have : c.perimeter = sideLeft (T.path ω) a c.time - sidePath (T.path ω) a c.time := n1
    linarith
  have e5 := hP s hs
  have e6 : s * c.perimeter = h - sidePath (T.path ω) a c.time := div_mul_cancel₀ _ hp0.ne'
  rw [e6] at e5
  refine e5.symm.trans ?_
  have hf : forward c = S07.toBool a := by unfold forward; rw [hnp, hcs]; cases a <;> rfl
  rw [hf]
  change T.map ω n _ = T.map ω n _
  congr 2
  cases a
  · simp only [S07.toBool, kidSeat, hper]; rfl
  · simp only [S07.toBool, kidSeat, hper]; rfl

end step

section fan
variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z} {z : Z}

/-- A rim which goes on in a child: the labels of the disk and of the child at one position. -/
theorem child_label (hg : P913.SampleGood Φ z) {R : Rim} (hR : 0 < R.rate) {a : List ℕ} {i : ℕ} {b : List ℕ}
    (hne : (R.child (Φ.path z a) i b).birth ≠ b) (hF : ¬ Φ.Fresh z (a ++ [i])) :
    (R.child (Φ.path z a) i b).birth = R.birth ∧ 0 < (R.child (Φ.path z a) i b).rate ∧
      ∀ p ∈ Ioo (R.child (Φ.path z a) i b).lo (R.child (Φ.path z a) i b).hi, p ∈ Ioo R.lo R.hi ∧
        (T.disk (Φ.node z a)).label (R.own p) = T.map (Φ.node z a) (bySize (Φ.path z a) i)
          ((T.disk (Φ.node z (a ++ [i]))).label ((R.child (Φ.path z a) i b).own p)) := by
  have hS : StepGeometry (T.step (Φ.node z a)) := (hg.1 a).1.1
  have hv : CornerRegular (Φ.path z a) := hS.2.2.1.1
  have hnode : T.disk (Φ.node z (a ++ [i])) = T.disk (T.shift (bySize (Φ.path z a) i) (Φ.node z a)) := by
    rw [hg.2 a i]; unfold FanSpace.given; dsimp only; rw [ite_eq_right hF]
  rcases hj : jumpEnumeration (Φ.path z a) (bySize (Φ.path z a) i) with _ | ⟨t, d⟩
  · unfold Rim.child at hne; rw [hj] at hne; exact absurd rfl hne
  have e : R.child (Φ.path z a) i b = if 0 < sideJump (Φ.path z a) d t then Rim.whole b else R.pass (Φ.path z a) t d b := by
    unfold Rim.child; rw [hj]
  rw [e] at hne ⊢
  split_ifs at hne ⊢ with h1
  · exact absurd rfl hne
  have hJ : IsJump (Φ.path z a) (t, d) := ((P142.isJumpEnumeration.2 _).1 (t, d)).2 ⟨_, hj⟩
  have hneg : sideJump (Φ.path z a) d t < 0 := lt_of_le_of_ne (not_lt.1 h1) hJ.2.2
  have hpos : 0 < |sideJump (Φ.path z a) d t| := abs_pos.2 hneg.ne
  have habs : |sideJump (Φ.path z a) d t| = sideLeft (Φ.path z a) d t - sidePath (Φ.path z a) d t := by
    rw [abs_of_neg hneg]; unfold sideJump; ring
  rw [hnode]
  have key : ∀ {h p : ℝ}, sidePath (Φ.path z a) d t < h → h < lowest (Φ.path z a) d t → R.own p = P1378.seat (Φ.path z a) d h →
      (T.disk (Φ.node z a)).label (R.own p) = T.map (Φ.node z a) (bySize (Φ.path z a) i)
        ((T.disk (T.shift (bySize (Φ.path z a) i) (Φ.node z a))).label (kidSeat (Φ.path z a) d t h)) := fun h2 h3 h4 => by
    rw [h4]; exact step_label hS hj hneg h2 h3
  have own' : ∀ (w p : ℝ), (p - R.back w) * (R.rate / |sideJump (Φ.path z a) d t|) = (R.own p - w) / |sideJump (Φ.path z a) d t| := fun w p => by
    unfold Rim.own Rim.back; field_simp; ring
  unfold Rim.pass at hne ⊢
  cases d with
  | left =>
    dsimp only at hne ⊢
    split_ifs at hne ⊢ with h2
    · refine ⟨rfl, div_pos hR hpos, fun p hp => ?_⟩
      obtain ⟨k1, k2⟩ := max_lt_iff.1 hp.1
      obtain ⟨k3, k4⟩ := lt_min_iff.1 hp.2
      have k5 := (P1378.back_lt hR).1 k2
      have k6 := (P1378.lt_back hR).1 k4
      refine ⟨⟨k1, k3⟩, ?_⟩
      rw [key (h := sidePath (Φ.path z a) .left 0 - R.own p) (by linarith) (by linarith) (by simp only [P1378.seat]; ring)]
      congr 1
      change _ = LoopDisk.label _ ((p - R.back _) * (R.rate / _))
      rw [own', ← P660.label_shift _ _ 1]
      congr 1
      simp only [kidSeat, Int.cast_one]
      field_simp
      rw [habs]; ring
    · exact absurd rfl hne
  | right =>
    dsimp only at hne ⊢
    split_ifs at hne ⊢ with h2
    · refine ⟨rfl, div_pos hR hpos, fun p hp => ?_⟩
      obtain ⟨k1, k2⟩ := max_lt_iff.1 hp.1
      obtain ⟨k3, k4⟩ := lt_min_iff.1 hp.2
      have k5 := (P1378.back_lt hR).1 k2
      have k6 := (P1378.lt_back hR).1 k4
      refine ⟨⟨k1, k3⟩, ?_⟩
      rw [key (h := R.own p - sidePath (Φ.path z a) .left 0) (by linarith) (by linarith) (by simp only [P1378.seat]; ring)]
      congr 1
      change _ = LoopDisk.label _ ((p - R.back _) * (R.rate / _))
      rw [own']
      congr 1
      simp only [kidSeat]
      ring
    · exact absurd rfl hne

/-- **Labels of a birth on later cells.** `b` is a fresh birth and its rim is still on the cell at `b ++ a`, between `lo` and `hi`: the labels of the
disk at `b` between these positions (counted from its source) are the labels of the cell at the positions which the rim says. -/
theorem window_label (h0 : Φ.start = none) (hg : P913.SampleGood Φ z) {b : List ℕ} (hb : Φ.Fresh z b) (a : List ℕ)
    (ha : (Φ.rim z (b ++ a)).birth = b) : 0 < (Φ.rim z (b ++ a)).rate ∧ ∀ p ∈ Ioo (Φ.rim z (b ++ a)).lo (Φ.rim z (b ++ a)).hi,
      (T.disk (Φ.node z b)).label p = Φ.viewFrom z b a ((T.disk (Φ.node z (b ++ a))).label ((Φ.rim z (b ++ a)).own p)) := by
  induction a using List.reverseRecOn with
  | nil =>
    rw [List.append_nil, P1480.fresh_rim h0 hb]
    refine ⟨one_pos, fun p _ => ?_⟩
    change _ = id _
    simp [Rim.whole, Rim.own]
  | append_singleton a i ih =>
    have hlen : b ≠ (b ++ a) ++ [i] := fun h => by
      have := congrArg List.length h
      simp only [List.length_append, List.length_singleton] at this; omega
    rw [← List.append_assoc] at ha ⊢
    rw [P660.rim_snoc] at ha ⊢
    have hF : ¬ Φ.Fresh z ((b ++ a) ++ [i]) := fun h => hlen (by
      have := h.1; rw [P660.rim_snoc] at this; exact ha.symm.trans this)
    have hR : 0 < (Φ.rim z (b ++ a)).rate := by
      rcases P1272.child_or (Φ.rim z (b ++ a)) (Φ.path z (b ++ a)) i ((b ++ a) ++ [i]) with h2 | ⟨h2, -⟩
      · rw [h2] at ha; exact absurd ha.symm hlen
      · exact (ih (h2.symm.trans ha)).1
    obtain ⟨c1, c2, c3⟩ := child_label hg hR (a := b ++ a) (i := i) (b := (b ++ a) ++ [i]) (by rw [ha]; exact hlen) hF
    refine ⟨c2, fun p hp => ?_⟩
    obtain ⟨d1, d2⟩ := c3 p hp
    rw [(ih (c1.symm.trans ha)).2 p d1, d2, viewFrom_append]
    rfl

end fan
end CriticalFK.P1702
#print axioms CriticalFK.P1702.step_label
#print axioms CriticalFK.P1702.window_label
