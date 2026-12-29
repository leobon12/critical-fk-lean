import CriticalFK.P472Tip

/-! P472, part 39: **the contour map of one good sample is continuous.** -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped ENNReal NNReal
namespace CriticalFK.P472
open S05 S44 S07
open P112 (Marks)
open P106 (Gen)
open P114 (lab)

variable {h : IGBlueprint.HField} {d : S05.MarkedD} {g : Geometry}

theorem label_int (ν : Measure ℂ) (p : ℂ) {t : ℝ} (ht : Int.fract t = 0) : S04.boundaryLabel ν p t = p := by
  have : S04.boundaryLabel ν p t = S04.boundaryLabel ν p 0 := by unfold S04.boundaryLabel; rw [ht, Int.fract_zero]
  rw [this, P114.label_zero]

/-- Both ends of the boundary of a child are its root on the trunk. -/
theorem Env.image_ends (E : Env h d g) {n : ℕ} {x : PinchDisk S05.D} (hx : rawCut 2 d g n = some x) :
    (pinchChild 2 d g x).image 0 = parentTrace d g x.time ∧ (pinchChild 2 d g x).image x.perimeter = parentTrace d g x.time := by
  obtain ⟨-, -, -, i4⟩ := P112.pinch_run E.smp.marks E.smp.crit.gen.tame E.smp.crit.gen.full0 hx
  have e : x.root = parentTrace d g x.time := by rw [(P100.raw_iff.1 hx).2.2]; rfl
  have hp := (E.child n x hx).per
  constructor
  · show x.chart (S04.boundaryLabel _ (incomingPrime d g x) _) = _
    rw [label_int _ _ (by split_ifs <;> simp), i4, e]
  · show x.chart (S04.boundaryLabel _ (incomingPrime d g x) _) = _
    rw [label_int _ _ (by split_ifs <;> simp [neg_div, div_self hp.ne']), i4, e]

/-- **One aperture, one child.** -/
theorem Smp.child_ap (S : Smp h d g) {a : Side} {t : ℝ≥0} (ht : (t : ℝ≥0∞) < (branchPath (cutReadout 2 (d, g))).1)
    (hlt : contourBefore (branchPath (cutReadout 2 (d, g))) a t < contourAfter (branchPath (cutReadout 2 (d, g))) a t) :
    ∃ n x, rawCut 2 d g n = some x ∧ (quantumClock 2 d g x.time).toNNReal = t ∧ x.side = toBool a ∧
      (x.positive = true ↔ 0 < sideJump (branchPath (cutReadout 2 (d, g))) a t) ∧
      x.perimeter = |sideJump (branchPath (cutReadout 2 (d, g))) a t| ∧
      ∀ u ∈ Ioo (contourBefore (branchPath (cutReadout 2 (d, g))) a t) (contourAfter (branchPath (cutReadout 2 (d, g))) a t),
      S09.branchPoint (cutReadout 2 (d, g)) a u = (pinchChild 2 d g x).image (contourHeight (branchPath (cutReadout 2 (d, g))) a u -
        (if x.positive then sideLeft (branchPath (cutReadout 2 (d, g))) a t else sidePath (branchPath (cutReadout 2 (d, g))) a t)) := by
  obtain ⟨u₀, h1, h2⟩ := exists_between hlt
  obtain ⟨n, x, hx, x1, x2, x3, x4, -⟩ := S.image_ap ht h1 h2
  refine ⟨n, x, hx, x1, x2, x3, x4, fun u hu => ?_⟩
  obtain ⟨m, y, hy, y1, -, -, -, y5⟩ := S.image_ap ht hu.1 hu.2
  have : quantumClock 2 d g x.time = quantumClock 2 d g y.time := by rw [← S.coe, ← S.coe y.time, x1, y1]
  obtain rfl := S.one hx hy this
  obtain rfl := Option.some.inj (hx.symm.trans hy)
  exact y5

/-- The difference of the contour map and the trunk. -/
def dev (b : S07.CriticalBranch) (a : Side) (r : ℝ) : ℂ :=
  open Classical in if ∃ t : ℝ≥0, (t : ℝ≥0∞) < (branchPath b).1 ∧ r ∈ Ioo (contourBefore (branchPath b) a t) (contourAfter (branchPath b) a t) then
    S09.branchPoint b a r - completedTrunk b (contourTime (branchPath b) a r) else 0

theorem Full4.dev_cont (E : Full4 h d g) (a : Side) : Continuous (dev (cutReadout 2 (d, g)) a) := by
  have S := E.env.smp
  have hv := S.corner
  set b := cutReadout 2 (d, g) with hb
  set v := branchPath b with hvd
  have hroot : ∀ {n : ℕ} {x : PinchDisk S05.D} {t : ℝ≥0}, rawCut 2 d g n = some x → (quantumClock 2 d g x.time).toNNReal = t →
      (t : ℝ≥0∞) < v.1 → completedTrunk b t = parentTrace d g x.time := fun {n x t} hx x1 ht => by
    rw [S.comp_trunk ht, ← x1, S.back_at hx]
  have hdev : ∀ {t : ℝ≥0} {r : ℝ}, (t : ℝ≥0∞) < v.1 → r ∈ Ioo (contourBefore v a t) (contourAfter v a t) →
      dev b a r = S09.branchPoint b a r - completedTrunk b t := fun {t r} ht hr => by
    unfold dev
    rw [ite_eq_left ⟨t, ht, hr⟩, P149.contourTime_of_between hr.1.le hr.2.le]
  have htip : ∀ {t : ℝ≥0} {r : ℝ}, (t : ℝ≥0∞) < v.1 → (r = contourBefore v a t ∨ r = contourAfter v a t) → dev b a r = 0 := fun {t r} ht hr => by
    unfold dev
    refine ite_eq_right ?_
    rintro ⟨s, hs, hrs⟩
    exact disjoint_left.1 (tps_opn (v := v) (a := a)) ⟨t, ht, hr⟩ (Or.inr (mem_iUnion.2 ⟨⟨s, hs⟩, hrs⟩))
  refine null_sum (ι := {t : ℝ≥0 // (t : ℝ≥0∞) < v.1}) (l := fun t => contourBefore v a t) (u := fun t => contourAfter v a t) ?_ ?_ ?_ ?_
  · intro r hr
    unfold dev
    refine ite_eq_right ?_
    rintro ⟨t, ht, k⟩
    exact hr ⟨t, ht⟩ k
  · rintro ⟨t, ht⟩
    dsimp only
    rcases (P183.before_le_after v a t).eq_or_lt with e | hlt
    · rw [e, Icc_self]; exact continuousOn_singleton _ _
    obtain ⟨n, x, hx, x1, x2, x3, x4, x5⟩ := S.child_ap ht hlt
    have hE := P183.after_lt_end hv.2.1 a ht
    have h0 := before_one (v := v) (a := a) t
    set low := (if x.positive then sideLeft v a t else sidePath v a t) with hlow
    have hG : ContinuousOn (fun u => (pinchChild 2 d g x).image (contourHeight v a u - low) - completedTrunk b t)
        (Icc (contourBefore v a t) (contourAfter v a t)) :=
      ((E.env.image_cont hx).comp_continuousOn (((P142.height_continuousOn hv (a := a)).mono
        (Icc_subset_Icc (by linarith) hE.le)).sub continuousOn_const)).sub continuousOn_const
    refine hG.congr fun u hu => ?_
    obtain ⟨c1, c2⟩ := E.env.image_ends hx
    have hj : sideJump v a t = sidePath v a t - sideLeft v a t := rfl
    obtain ⟨t1, t2⟩ := P142.height_tips hv (a := a) ht
    have hends : (pinchChild 2 d g x).image (sideLeft v a t - low) = completedTrunk b t ∧
        (pinchChild 2 d g x).image (sidePath v a t - low) = completedTrunk b t := by
      rw [hroot hx x1 ht]
      by_cases hp : x.positive = true
      · have hpos := x3.1 hp
        rw [hlow, ite_eq_left hp, sub_self]
        refine ⟨c1, ?_⟩
        rw [← hj, ← abs_of_pos hpos, ← x4]; exact c2
      · have hneg : sideJump v a t < 0 := lt_of_le_of_ne (not_lt.1 fun k => hp (x3.2 k)) (P143.jump_of_lt hlt).2.2
        rw [hlow, ite_eq_right hp, sub_self]
        refine ⟨?_, c1⟩
        rw [show sideLeft v a t - sidePath v a t = -sideJump v a t by rw [hj]; ring, ← abs_of_neg hneg, ← x4]; exact c2
    rcases hu.1.eq_or_lt with e | h1
    · rw [htip ht (Or.inl e.symm)]
      dsimp only
      rw [← e, t1, hends.1, sub_self]
    rcases hu.2.eq_or_lt with e | h2
    · rw [htip ht (Or.inr e)]
      dsimp only
      rw [e, t2, hends.2, sub_self]
    rw [hdev ht ⟨h1, h2⟩, x5 u ⟨h1, h2⟩]
  · intro ε hε
    let φ : ℕ → ℝ≥0 := fun n => match rawCut 2 d g n with
      | some x => (quantumClock 2 d g x.time).toNNReal
      | none => 0
    refine Set.Finite.of_finite_image (f := Subtype.val) (((S.crit.images_small S.marks hε).image φ).subset ?_) Subtype.val_injective.injOn
    rintro _ ⟨⟨t, ht⟩, ⟨r, hr, hrε⟩, rfl⟩
    dsimp only at hr ⊢
    obtain ⟨n, x, hx, x1, x2, x3, x4, x5⟩ := S.child_ap ht (hr.1.trans hr.2)
    refine ⟨n, ⟨x, hx, contourHeight v a r - (if x.positive then sideLeft v a t else sidePath v a t), ?_⟩, ?_⟩
    · rw [hdev ht hr, x5 r hr, hroot hx x1 ht, ← dist_eq_norm] at hrε
      exact hrε
    · show (match rawCut 2 d g n with | some x => (quantumClock 2 d g x.time).toNNReal | none => 0) = t
      rw [hx]; exact x1
  · rintro ⟨t, ht⟩
    exact ⟨htip ht (Or.inl rfl), htip ht (Or.inr rfl)⟩

theorem time_mono (v : CornerPath) (a : Side) : Monotone (contourTime v a) := fun x y hxy =>
  (P142.contourTime_le x _).2 (hxy.trans ((P142.contourTime_le y _).1 le_rfl))

/-- After the front the contour map is the trunk with the deviation. -/
theorem Full4.point_eq (E : Full4 h d g) (a : Side) {r : ℝ} (hr : r ∈ Icc 1 (contourEnd (branchPath (cutReadout 2 (d, g))) a)) :
    S09.branchPoint (cutReadout 2 (d, g)) a r = completedTrunk (cutReadout 2 (d, g)) (contourTime (branchPath (cutReadout 2 (d, g))) a r) +
      dev (cutReadout 2 (d, g)) a r := by
  have S := E.env.smp
  have hv := S.corner
  set b := cutReadout 2 (d, g) with hb
  set v := branchPath b with hvd
  by_cases hin : ∃ t : ℝ≥0, (t : ℝ≥0∞) < v.1 ∧ r ∈ Ioo (contourBefore v a t) (contourAfter v a t)
  · unfold dev; rw [ite_eq_left hin]; ring
  have h0 : dev b a r = 0 := by unfold dev; exact ite_eq_right hin
  rw [h0, add_zero]
  unfold S09.branchPoint
  rw [dite_eq_left ⟨by linarith [hr.1], hr.2⟩]
  rcases hr.1.eq_or_lt with h1 | h1
  · subst h1
    have e1 : occurrenceImage b ⟨(a, 1), by linarith [hr.1], hr.2⟩ = b.parent.point (toBool a) (contourHeight v a 1) := by
      unfold occurrenceImage; exact ite_eq_left le_rfl
    have e2 : contourTime v a 1 = 0 := by
      refine le_antisymm ((P142.contourTime_le 1 0).2 ?_) zero_le
      exact (before_one (v := v) (a := a) 0).trans (P183.before_le_after v a 0)
    rw [e1, front_height le_rfl, one_mul, e2, completedTrunk_before _ _ (show ((0 : ℝ≥0) : ℝ≥0∞) < b.exploration.lifetime by rw [ENNReal.coe_zero]; exact hv.1), E.front_end a]
  rcases hr.2.eq_or_lt with h2 | h2
  · rw [P149.occurrenceImage_target]
    · rw [h2, time_end hv.2.1]
      exact (completedTrunk_after _ _ (by rw [ENNReal.coe_toNNReal hv.2.1.ne]; exact le_rfl)).symm
    · exact fun a => P142.one_lt_end hv
    · exact fun a => P149.parentComponent_point_zero d a
    · exact Or.inr h2
  have hlife := P149.contourTime_before_lifetime hv h1 h2
  unfold occurrenceImage
  dsimp only
  rw [ite_eq_right (not_le.2 h1), ite_eq_right (not_le.2 h2), ite_eq_right fun k => hin ⟨_, hlife, k.1, k.2⟩]
  exact (completedTrunk_before _ _ hlife).symm

/-- **The contour map is continuous.** -/
theorem Full4.point_cont (E : Full4 h d g) (a : Side) :
    ContinuousOn (S09.branchPoint (cutReadout 2 (d, g)) a) (Icc 0 (contourEnd (branchPath (cutReadout 2 (d, g))) a)) := by
  have S := E.env.smp
  have hv := S.corner
  set b := cutReadout 2 (d, g) with hb
  set v := branchPath b with hvd
  have hE := P142.one_lt_end (a := a) hv
  have h1 : ContinuousOn (S09.branchPoint b a) (Icc 0 1) := by
    obtain ⟨l, hl, hG⟩ := E.disk.good.len
    have hA := good_circle E.disk.good.atom hG
    rw [E.disk.len] at hA
    have hc : Continuous ((parentComponent d).point (toBool a)) := by
      have : Continuous (lab (d.1.1.2.2 : Measure ℂ) d.2 ((d.1.1.2.2 : Measure ℂ) univ).toReal (toBool a)) := lab_cont hl hA S.marks.2.1 _
      exact this
    refine (hc.comp_continuousOn ((P142.height_continuousOn hv (a := a)).mono (Icc_subset_Icc_right hE.le))).congr fun u hu => ?_
    exact image_front d g hu.1 hu.2 (hu.2.trans hE.le)
  have h2 : ContinuousOn (S09.branchPoint b a) (Icc 1 (contourEnd v a)) := by
    have h3 : ContinuousOn (fun r => completedTrunk b (contourTime v a r)) (Icc 1 (contourEnd v a)) := by
      refine S.trunk_simple.1.comp (time_cont v a).continuousOn fun r hr => ⟨zero_le, ?_⟩
      show contourTime v a r ≤ v.1.toNNReal
      rw [← time_end hv.2.1 a]; exact time_mono v a hr.2
    exact (h3.add (E.dev_cont a).continuousOn).congr fun r hr => E.point_eq a hr
  have := h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
  rwa [Icc_union_Icc_eq_Icc zero_le_one hE.le] at this

end CriticalFK.P472
