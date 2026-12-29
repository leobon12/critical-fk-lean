import CriticalFK.P472Contacts
import CriticalFK.P472Labels
import CriticalFK.P149OccurrenceSeparation

/-! P472, part 49: facts of one good sample for the carrier map: the mass of the parent, the tips, and the label of a child in its aperture. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped ENNReal NNReal
namespace CriticalFK.P472
open S05 S44 P112 S04 P88 S07
open P106 (Gen)
open P114 (sg tch tgt pp Aff lab lift Transports tch_cht tgt_spec conf_tch lab_zero boundary_eq ball_disk)

variable {d : S05.MarkedD} {g : Geometry}

/-- The state at time zero has at most the mass of the parent. -/
theorem start_mass (hd : Marks d) (hg : Gen g) (hD : DFull d.1.1) (HB : Good4 (P114.kf 2 (stateAt 2 d g 0))) :
    P114.mass (stateAt 2 d g 0) ≤ ((d.1.1.2.2 : Measure ℂ) univ).toReal := by
  have hB : 0 < P114.mass (stateAt 2 d g 0) := (fine_boundary4 HB).2.1
  have hU := target_start hd hg
  have hC := tch_cht hd hg.tame hg.full0 0
  rw [hU] at hC
  obtain ⟨eB, nB⟩ := P114.pos_boundary hB
  obtain ⟨ta, tb⟩ := tgt_spec hd hg.tame hg.full0 0
  have hball : IGBlueprint.D = Metric.ball (0 : ℂ) 1 := P104.ball_eq
  have hrim : ∀ x, ‖x‖ = 1 → ‖tch d g 0 x‖ = 1 := by
    obtain ⟨θ, hθ⟩ := P100.exists_aut_ball (f := tch d g 0) hC.diff (hball ▸ hC.bij)
    have h2 : EqOn (tch d g 0) (autMap θ) (Metric.closedBall 0 1) := by
      refine hθ.of_subset_closure hC.cont (P88.autMap_cont θ) Metric.ball_subset_closedBall ?_
      rw [closure_ball (0 : ℂ) one_ne_zero]
    intro x hx
    rw [h2 (mem_closedBall_zero_iff.2 hx.le)]
    exact P88.autMap_circle θ hx
  have hR : P114.Rel (tch d g 0) univ d.2 (tgt d g 0) := by
    refine ⟨conf_tch hd hg.tame hg.full0 0, hC.cont, isOpen_univ, ?_, hd.2.1, ta, tb, mem_univ _⟩
    rintro z ⟨-, hz⟩
    exact hC.bij.surjOn (hball ▸ hz)
  have htr : Transports (tch d g 0) univ (d.1.1.2.2 : Measure ℂ) (stateAt 2 d g 0).boundary := fun S hS h1 => by
    rw [eB, ← hD.len]
    refine transport hD.good (conf_tch hd hg.tame hg.full0 0) hC.cont ?_ (cr_ne nB) isOpen_univ (fun x hx _ => hrim x hx) hS h1
    show P114.kf 2 (stateAt 2 d g 0) = _
    rw [P114.kf_state hd hg.tame hg.full0, P100.read_unit 2 d.1.1, MoT.chg_comp 2 P88.conf_cayley (P114.conf_lift (conf_tch hd hg.tame hg.full0 0))]
    refine MoT.S03S2.chg_congr' 2 (fun z hz => ?_) _
    have h1 : ‖S04.cayley z‖ < 1 := P88.cayley_lt hz
    have h2 := (P114.Rel.maps hR) (mem_ball_zero_iff.2 h1)
    show tch d g 0 (S04.cayley z) = S04.cayley (S04.uncayley (tch d g 0 (S04.cayley z)))
    rw [P88.cayley_uncayley (P88.ne_one_of (mem_ball_zero_iff.1 h2))]
  have hoff : (stateAt 2 d g 0).boundary S04.boundaryCircleᶜ = 0 := by rw [eB]; exact P114.LM_off _ _
  have h2 : (stateAt 2 d g 0).boundary univ ≤ (d.1.1.2.2 : Measure ℂ) univ := by
    have hS : MeasurableSet S04.boundaryCircle := (isClosed_eq continuous_norm continuous_const).measurableSet
    rw [← measure_add_measure_compl hS, hoff, add_zero, htr _ hS fun x hx => ⟨hx, mem_univ _⟩]
    exact measure_mono (subset_univ _)
  exact ENNReal.toReal_mono (measure_ne_top _ _) h2

variable {h : IGBlueprint.HField}

/-- The boundary of the parent. -/
theorem Full4.parent_circle (E : Full4 h d g) : 0 < ((d.1.1.2.2 : Measure ℂ) univ).toReal ∧
    CircleLength (d.1.1.2.2 : Measure ℂ) ((d.1.1.2.2 : Measure ℂ) univ).toReal := by
  obtain ⟨l, hl, h1⟩ := E.disk.good.len
  have hA := good_circle E.disk.good.atom h1
  rw [E.disk.len] at hA
  have e : ((d.1.1.2.2 : Measure ℂ) univ).toReal = l := by rw [hA.2.1, ENNReal.toReal_ofReal hl.le]
  rw [e]; exact ⟨hl, hA⟩

/-- **The two sides at time zero have together the length of the parent.** -/
theorem Full4.parent_sum (E : Full4 h d g) : ((d.1.1.2.2 : Measure ℂ) univ).toReal =
    sidePath (branchPath (cutReadout 2 (d, g))) .left 0 + sidePath (branchPath (cutReadout 2 (d, g))) .right 0 := by
  have S := E.env.smp
  obtain ⟨hM, hA⟩ := E.parent_circle
  set M := ((d.1.1.2.2 : Measure ℂ) univ).toReal with hMd
  have hs : Survives (pinchRun 2 d g) 0 := S.corner.1
  have v1 : sideValue ((pinchRun 2 d g).lengths.val 0) false = sidePath (branchPath (cutReadout 2 (d, g))) .left 0 := P184.value_eq _ .left
  have v2 : sideValue ((pinchRun 2 d g).lengths.val 0) true = sidePath (branchPath (cutReadout 2 (d, g))) .right 0 := P184.value_eq _ .right
  have p1 := E.env.run.side_pos hs false
  have p2 := E.env.run.side_pos hs true
  have e1 := (E.front_end .left).symm.trans (E.front_end .right)
  have hz := S.complete_zero
  have h0 := E.env.zero
  unfold P114.stq at h0
  rw [hz] at h0
  have hle : sideValue ((pinchRun 2 d g).lengths.val 0) false + sideValue ((pinchRun 2 d g).lengths.val 0) true ≤ M := by
    rw [E.env.raw_zero, hz]
    refine le_trans (le_of_eq ?_) (start_mass S.marks S.crit.gen E.disk h0)
    show (_ : ℝ) + (P114.mass (stateAt 2 d g 0) - _) = _
    exact add_sub_cancel _ _
  rw [v1, v2] at hle
  rw [v1] at p1; rw [v2] at p2
  have e2 : boundaryLabel (d.1.1.2.2 : Measure ℂ) d.2 (-(sidePath (branchPath (cutReadout 2 (d, g))) .left 0) / M) =
      boundaryLabel (d.1.1.2.2 : Measure ℂ) d.2 (sidePath (branchPath (cutReadout 2 (d, g))) .right 0 / M) := e1
  obtain ⟨n, hn⟩ := P114.label_eq_int hM hA S.marks.2.1 e2
  have h3 : sidePath (branchPath (cutReadout 2 (d, g))) .left 0 + sidePath (branchPath (cutReadout 2 (d, g))) .right 0 = -n * M := by
    field_simp at hn; linarith
  have h4 : (0 : ℝ) < -n := by by_contra k; push Not at k; nlinarith
  have h5 : (-n : ℝ) ≤ 1 := by by_contra k; push Not at k; nlinarith
  have h4' : 0 < -n := by exact_mod_cast h4
  have h5' : -n ≤ 1 := by exact_mod_cast h5
  obtain rfl : n = -1 := by omega
  push_cast at h3; linarith

/-- A place of the front. -/
theorem front_label (d : S05.MarkedD) (g : Geometry) (hv : CornerRegular (branchPath (cutReadout 2 (d, g)))) {a : Side} {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    S09.branchPoint (cutReadout 2 (d, g)) a u = boundaryLabel (d.1.1.2.2 : Measure ℂ) d.2
      ((if toBool a then u * sd (sidePath (branchPath (cutReadout 2 (d, g))) .left 0) (sidePath (branchPath (cutReadout 2 (d, g))) .right 0) (toBool a)
        else -(u * sd (sidePath (branchPath (cutReadout 2 (d, g))) .left 0) (sidePath (branchPath (cutReadout 2 (d, g))) .right 0) (toBool a))) /
        ((d.1.1.2.2 : Measure ℂ) univ).toReal) := by
  rw [image_front d g hu.1 hu.2 (hu.2.trans (P142.one_lt_end (a := a) hv).le), front_height hu.2]
  cases a <;> rfl

/-- **The tips.** -/
theorem Full4.tip_val (E : Full4 h d g) {t : ℝ≥0} {u : Occurrence (branchPath (cutReadout 2 (d, g)))}
    (hu : IsTipCopy (branchPath (cutReadout 2 (d, g))) t u) :
    S09.branchPoint (cutReadout 2 (d, g)) u.val.1 u.val.2 = completedTrunk (cutReadout 2 (d, g)) t := by
  have S := E.env.smp
  rw [← point_occ, completedTrunk_before _ _ hu.1]
  rcases eq_or_ne t 0 with rfl | ht
  · have hu1 := P149.zero_tip_parameter S.corner u hu
    have h1 : occurrenceImage (cutReadout 2 (d, g)) u = (cutReadout 2 (d, g)).parent.point (toBool u.val.1)
        (contourHeight (branchPath (cutReadout 2 (d, g))) u.val.1 u.val.2) := by unfold occurrenceImage; exact ite_eq_left hu1.le
    rw [h1, hu1, front_height le_rfl, one_mul]
    exact (E.front_end _).symm
  · exact P149.occurrenceImage_positive_tip _ S.corner (pos_iff_ne_zero.2 ht) u hu

/-- The chart of a child. -/
theorem Env.child_cht (E : Env h d g) {n : ℕ} {x : PinchDisk S05.D} (hx : rawCut 2 d g n = some x) :
    Cht (bornRegion d g (rationalPoint n)) x.chart := by
  rw [(P100.raw_iff.1 hx).2.2]; exact (P100.raw_iff.1 hx).1.chart E.smp.marks E.smp.crit.fair

/-- The coordinate of a place of a closed aperture. -/
theorem ap_coord {v : CornerPath} {a : Side} (hv : CornerRegular v) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < v.1) (hlt : contourBefore v a t < contourAfter v a t) {x : ℝ}
    (hx : x ∈ Icc (contourBefore v a t) (contourAfter v a t)) : ∃ r ∈ Icc (0 : ℝ) 1,
      r * (contourAfter v a t - contourBefore v a t) = x - contourBefore v a t ∧ contourHeight v a x = sideLeft v a t + r * sideJump v a t := by
  obtain ⟨t1, t2⟩ := P142.height_tips hv (a := a) ht
  rcases hx.1.eq_or_lt with e | h1
  · exact ⟨0, by norm_num, by rw [← e]; ring, by rw [← e, t1]; ring⟩
  rcases hx.2.eq_or_lt with e | h2
  · refine ⟨1, by norm_num, by rw [e]; ring, ?_⟩
    rw [e, t2, show sideJump v a t = sidePath v a t - sideLeft v a t from rfl]; ring
  · obtain ⟨r, r0, r1, r2, r3⟩ := ap_height hv ht h1 h2
    exact ⟨r, ⟨r0.le, r1.le⟩, r2, r3⟩

/-- **The child of an aperture**, with both ends. -/
theorem Full4.child_full (E : Full4 h d g) {a : Side} {t : ℝ≥0} (ht : (t : ℝ≥0∞) < (branchPath (cutReadout 2 (d, g))).1)
    (hlt : contourBefore (branchPath (cutReadout 2 (d, g))) a t < contourAfter (branchPath (cutReadout 2 (d, g))) a t) :
    ∃ n x, ∃ q : ℝ → ℝ, rawCut 2 d g n = some x ∧ (quantumClock 2 d g x.time).toNNReal = t ∧
      ContinuousOn q (Icc (contourBefore (branchPath (cutReadout 2 (d, g))) a t) (contourAfter (branchPath (cutReadout 2 (d, g))) a t)) ∧
      BijOn q (Icc (contourBefore (branchPath (cutReadout 2 (d, g))) a t) (contourAfter (branchPath (cutReadout 2 (d, g))) a t)) (Icc 0 x.perimeter) ∧
      ((q (contourBefore (branchPath (cutReadout 2 (d, g))) a t) = 0 ∧ q (contourAfter (branchPath (cutReadout 2 (d, g))) a t) = x.perimeter) ∨
        (q (contourBefore (branchPath (cutReadout 2 (d, g))) a t) = x.perimeter ∧ q (contourAfter (branchPath (cutReadout 2 (d, g))) a t) = 0)) ∧
      ∀ u ∈ Icc (contourBefore (branchPath (cutReadout 2 (d, g))) a t) (contourAfter (branchPath (cutReadout 2 (d, g))) a t),
        S09.branchPoint (cutReadout 2 (d, g)) a u = (pinchChild 2 d g x).image (q u) := by
  have S := E.env.smp
  have hv := S.corner
  set v := branchPath (cutReadout 2 (d, g)) with hvd
  obtain ⟨n, x, hx, x1, x2, x3, x4, x5⟩ := S.child_ap ht hlt
  obtain ⟨c1, c2⟩ := E.env.image_ends hx
  have hper := (E.env.child n x hx).per
  have hE := P183.after_lt_end hv.2.1 a ht
  have h0 := before_one (v := v) (a := a) t
  obtain ⟨t1, t2⟩ := P142.height_tips hv (a := a) ht
  have hj : sideJump v a t = sidePath v a t - sideLeft v a t := rfl
  set low := (if x.positive then sideLeft v a t else sidePath v a t) with hlow
  have hd : 0 < contourAfter v a t - contourBefore v a t := by linarith
  -- the two shapes of the coordinate
  have shape : (sideLeft v a t - low = 0 ∧ sideJump v a t = x.perimeter) ∨ (sideLeft v a t - low = x.perimeter ∧ sideJump v a t = -x.perimeter) := by
    by_cases hp : x.positive = true
    · left; rw [hlow, ite_eq_left hp, x4, abs_of_pos (x3.1 hp)]; exact ⟨sub_self _, rfl⟩
    · have hneg : sideJump v a t < 0 := lt_of_le_of_ne (not_lt.1 fun k => hp (x3.2 k)) (P143.jump_of_lt hlt).2.2
      right; rw [hlow, ite_eq_right hp, x4, abs_of_neg hneg]; exact ⟨by rw [hj]; ring, by ring⟩
  have hrange : ∀ u ∈ Icc (contourBefore v a t) (contourAfter v a t), contourHeight v a u - low ∈ Icc 0 x.perimeter := fun u hu => by
    obtain ⟨r, hr, -, e⟩ := ap_coord hv ht hlt hu
    rcases shape with ⟨s1, s2⟩ | ⟨s1, s2⟩
    · rw [e, s2]; constructor <;> nlinarith [hr.1, hr.2]
    · rw [e, s2]; constructor <;> nlinarith [hr.1, hr.2]
  have hends : (contourHeight v a (contourBefore v a t) - low = 0 ∧ contourHeight v a (contourAfter v a t) - low = x.perimeter) ∨
      (contourHeight v a (contourBefore v a t) - low = x.perimeter ∧ contourHeight v a (contourAfter v a t) - low = 0) := by
    rw [t1, t2, show sidePath v a t = sideLeft v a t + sideJump v a t by rw [hj]; ring]
    rcases shape with ⟨s1, s2⟩ | ⟨s1, s2⟩
    · exact Or.inl ⟨s1, by linarith⟩
    · exact Or.inr ⟨s1, by linarith⟩
  have hc : ContinuousOn (fun u => contourHeight v a u - low) (Icc (contourBefore v a t) (contourAfter v a t)) :=
    ((P142.height_continuousOn hv (a := a)).mono (Icc_subset_Icc (by linarith) hE.le)).sub continuousOn_const
  refine ⟨n, x, fun u => contourHeight v a u - low, hx, x1, hc, ⟨hrange, ?_, ?_⟩, hends, ?_⟩
  · intro u hu w hw e
    exact aperture_inj hv ht hlt hu hw (sub_left_inj.1 e)
  · intro q hq
    rcases hends with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact intermediate_value_Icc hlt.le hc (by rw [e1, e2]; exact hq)
    · exact intermediate_value_Icc' hlt.le hc (by rw [e1, e2]; exact hq)
  · have hroot : parentTrace d g x.time = completedTrunk (cutReadout 2 (d, g)) t := by
      rw [S.comp_trunk ht, ← x1, S.back_at hx]
    have hend : ∀ u, (u = contourBefore v a t ∨ u = contourAfter v a t) → S09.branchPoint (cutReadout 2 (d, g)) a u = (pinchChild 2 d g x).image (contourHeight v a u - low) := by
      intro u hu
      have hu' : u ∈ Icc (contourBefore v a t) (contourAfter v a t) := by rcases hu with rfl | rfl <;> constructor <;> linarith
      have k := E.tip_val (u := (⟨(a, u), by linarith [hu'.1], hu'.2.trans hE.le⟩ : Occurrence v)) (t := t) ⟨ht, hu⟩
      refine k.trans ?_
      rw [← hroot]
      rcases hu with rfl | rfl <;> rcases hends with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> simp only [e1, e2, c1, c2]
    intro u hu
    rcases hu.1.eq_or_lt with e | k1
    · exact hend u (Or.inl e.symm)
    rcases hu.2.eq_or_lt with e | k2
    · exact hend u (Or.inr e)
    · exact x5 u ⟨k1, k2⟩

end CriticalFK.P472
