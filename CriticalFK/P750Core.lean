import CriticalFK.P750Side
import CriticalFK.P750Region
import CriticalFK.P750Clock
import CriticalFK.P471CompletedShift
import CriticalFK.P472Split

/-! P750: the comparison at the separation of two targets, on one sample. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P750
open S05 S44 P471
open S04 (CircleLength)
open P114 (lab mass Alv Ma)
open S07 (MatchedJumps IntrinsicClock CornerRegular cutReadout branchPath IsJump sideJump sideLeft
  sidePath CornerPath)
variable {d d' : MarkedD} {g g' : Geometry}

/-- Just before a time at which only one side jumps, the total length is at most the sum of the
norms after and before. -/
theorem total_before {v : CornerPath} (hv : CornerRegular v) {t : ℝ≥0} (ht : 0 < t) {δ : ℝ}
    (hδ : 0 < δ) : ∀ᶠ r in 𝓝[<] t,
      (v.2.val r).1 + (v.2.val r).2 < ‖v.2.val t‖ + ‖Function.leftLim v.2.val t‖ + δ := by
  have hne : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  obtain ⟨L, hL⟩ := v.2.property.tendsto_nhdsLT t
  have e : Function.leftLim v.2.val t = L := leftLim_eq_of_tendsto hL
  have h1 : Tendsto (fun r => (v.2.val r).1) (𝓝[<] t) (𝓝 L.1) :=
    (continuous_fst.tendsto L).comp hL
  have h2 : Tendsto (fun r => (v.2.val r).2) (𝓝[<] t) (𝓝 L.2) :=
    (continuous_snd.tendsto L).comp hL
  have e1 : sideLeft v .left t = L.1 := leftLim_eq_of_tendsto h1
  have e2 : sideLeft v .right t = L.2 := leftLim_eq_of_tendsto h2
  have n1 : |(v.2.val t).1| ≤ ‖v.2.val t‖ := (Real.norm_eq_abs _).symm.le.trans (norm_fst_le _)
  have n2 : |(v.2.val t).2| ≤ ‖v.2.val t‖ := (Real.norm_eq_abs _).symm.le.trans (norm_snd_le _)
  have m1 : |L.1| ≤ ‖L‖ := (Real.norm_eq_abs _).symm.le.trans (norm_fst_le L)
  have m2 : |L.2| ≤ ‖L‖ := (Real.norm_eq_abs _).symm.le.trans (norm_snd_le L)
  have k : L.1 + L.2 < ‖v.2.val t‖ + ‖L‖ + δ := by
    rcases hv.2.2.2.2.2.2 t with h | h
    · have h : (v.2.val t).1 - sideLeft v .left t = 0 := h
      rw [e1] at h
      linarith [le_abs_self (v.2.val t).1, le_abs_self L.2]
    · have h : (v.2.val t).2 - sideLeft v .right t = 0 := h
      rw [e2] at h
      linarith [le_abs_self (v.2.val t).2, le_abs_self L.1]
  rw [e]
  exact (h1.add h2).eventually (gt_mem_nhds k)

/-- Both entries of a split are between zero and the total. -/
theorem split_norm (s : ℝ≥0) :
    ‖splitAt 2 d g s‖ ≤ (splitAt 2 d g s).1 + (splitAt 2 d g s).2 := by
  have h : (splitAt 2 d g s).1 ≤ ((stateAt 2 d g s).boundary univ).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (Measure.restrict_apply_le _ _ |>.trans
      (measure_mono (subset_univ _)))
  have h0 : 0 ≤ (splitAt 2 d g s).1 := ENNReal.toReal_nonneg
  have e : (splitAt 2 d g s).2 = ((stateAt 2 d g s).boundary univ).toReal - (splitAt 2 d g s).1 := rfl
  refine max_le ?_ ?_
  · rw [Real.norm_eq_abs, abs_of_nonneg h0]; linarith
  · rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]; linarith

/-- A target on the closure of the domain cut off at the time `T` is swallowed at this time. -/
theorem swallowed (hd : P112.Marks d) (hd' : P112.Marks d') (hx : d'.1.2 = d.1.2) (hg : P106.Gen g)
    (hg' : P106.Gen g') {p : ℂ} (hq : P100.Cuts d g p) (hcl : d'.2 ∈ closure (bornRegion d g p))
    {t : ℝ≥0} (hT : 0 < (birthTime d g p).toNNReal)
    (h : SameUntil d.1.2 d.2 d'.2 g g' (birthTime d g p).toNNReal t) {X : ℝ} (hX : X ≠ 0)
    (e : Ma d X = d'.2) :
    InteractingSLE.RealSwallowAt (P106.drv g) X (birthTime d g p).toNNReal := by
  refine ⟨NNReal.coe_pos.2 hT, fun s hs => ?_, fun hal => ?_⟩
  · lift s to ℝ≥0 using hs.1
    have hs2 := NNReal.coe_lt_coe.1 hs.2
    obtain ⟨t', h'⟩ := sameUntil_restrict h hs2.le
    refine (nbd_iff hd hg s hX).2 ?_
    rw [e]
    exact region_before hd hd' hx ⟨hg.tame, hg.full0⟩ hg'.tame hq hcl hs2 h'
  · have := (nbd_iff hd hg _ hX).1 hal
    rw [e] at this
    exact region_after hd hg.tame hq hcl this

/-- **The comparison at the separation.** -/
theorem comparison (hd : P112.Marks d) (hd' : P112.Marks d') (hx : d'.1.2 = d.1.2)
    (hf : d'.1.1 = d.1.1) (hg : P106.Gen g) (hg' : P106.Gen g') (hTo : Toured g) (hTo' : Toured g')
    (hreg : CornerRegular (branchPath (cutReadout 2 (d, g)))) (hM : MatchedJumps (cutReadout 2 (d, g)))
    (hI : IntrinsicClock (branchPath (cutReadout 2 (d, g)))) (hL : P230.Late d g) (hR : Rich d g)
    (hst : ∀ j, IsJump (branchPath (cutReadout 2 (d, g))) j →
      ∃ b, (cutReadout 2 (d, g)).exploration.remaining j.1 = some b ∧ P114.Reg b.disk.1.2.2 ∧
        P472.sp (b.disk, b.target) = (cutReadout 2 (d, g)).exploration.lengths.val j.1)
    (HA : P291.CG {0}ᶜ (parentHalf d)) {s : ℝ} (hs : 0 < s)
    (hν : CircleLength (P104.LM 2 (parentHalf d)) s) {m q : ℝ} (hq : 0 < q) (hqm : q < m) (hms : m < s)
    (hroot : lab (P104.LM 2 (parentHalf d)) d.2 s false m = d.1.2)
    (hlab : d'.2 = lab (P104.LM 2 (parentHalf d)) d.2 s false q)
    {n : ℕ} {ch : PinchDisk S05.D} {t0 : ℝ≥0}
    (hn : rawCut 2 (S07.geometricMarks d.1.2 d.2) g n = some ch) (hp : ch.positive = false)
    (hsame : SameUntil d.1.2 d.2 d'.2 g g' ch.time t0)
    {w : ℂ} (hw : ‖w‖ = 1) (hcw : ch.chart w = d'.2) :
    ∃ t : ℝ≥0, (t : ℝ≥0∞) < (branchPath (cutReadout 2 (d, g))).1 ∧
      min ((branchPath (cutReadout 2 (d, g))).2.val t).1 ((branchPath (cutReadout 2 (d, g))).2.val t).2 ≤ q ∧
      ∃ a < t, ∀ r : ℝ≥0, a < r → r < t →
        (pinchRun 2 d g).lengths.val r = splitAt 2 d g (completeAt 2 d g r) → (r : ℝ≥0∞) < duration 2 d' g' ∧
        ‖splitAt 2 d' g' (completeAt 2 d' g' r)‖ ≤ ‖(branchPath (cutReadout 2 (d, g))).2.val t‖ +
          ‖Function.leftLim (branchPath (cutReadout 2 (d, g))).2.val t‖ + 2 * q := by
  set v := branchPath (cutReadout 2 (d, g)) with hv
  obtain ⟨x, hxn, hxt, hxp, hcut, hT, hchart⟩ := raw_geometric hn
  have hfair : P100.Fair g := ⟨hg.tame, hg.full0⟩
  have hcl : d'.2 ∈ closure (bornRegion d g (rationalPoint n)) := by
    have hc : P112.Cht _ _ := P114.comp_cht hd hg.tame hg.full0 (P100.Cuts.comp hcut)
    rw [← hc.img, ← hcw, hchart]
    exact mem_image_of_mem _ (mem_closedBall_zero_iff.2 hw.le)
  have hret := negative_return hM hI hL hTo hreg hR hxn (hxp.trans hp)
  obtain ⟨a, -, hj, -⟩ := hM.1 n _ (offspring_of_raw hxn)
  rw [hxt] at hret
  have hj : IsJump v ((quantumClock 2 d g ch.time).toNNReal, a) := by rw [← hxt]; exact hj
  set t := (quantumClock 2 d g ch.time).toNNReal with ht
  have ht0 : 0 < t := hj.1
  have htl : (t : ℝ≥0∞) < v.1 := hj.2.1
  have hc0 : 0 < quantumClock 2 d g ch.time := Real.toNNReal_pos.1 ht0
  have hct : (t : ℝ) = quantumClock 2 d g ch.time := Real.coe_toNNReal _ hc0.le
  have hT0 : 0 < ch.time := by
    refine pos_iff_ne_zero.2 fun h => ?_
    rw [h, P114.clock_zero] at hc0
    exact lt_irrefl _ hc0
  -- the state after the cut
  obtain ⟨b, hb, hbr, hbs⟩ := hst _ hj
  have hb2 : stateAt 2 d g ch.time = b := by
    have hb' : (if (t : ℝ≥0∞) < duration 2 d g then some (stateAt 2 d g (completeAt 2 d g t)) else none) =
      some b := hb
    rw [ite_eq_left (show (t : ℝ≥0∞) < duration 2 d g from htl), hret] at hb'
    exact Option.some.inj hb'
  have hsplit : v.2.val t = splitAt 2 d g ch.time := by
    rw [← P472.sp_state 2 d g ch.time, hb2]; exact hbs.symm
  have hstate : mass (stateAt 2 d g ch.time) > 0 ∧
      CircleLength (stateAt 2 d g ch.time).boundary (mass (stateAt 2 d g ch.time)) := by
    rw [← hb2] at hbr
    exact hbr.length
  -- the other target on the line
  obtain ⟨a0, b0, ha0, hma⟩ := ma_affine hd
  obtain ⟨x₀, h1, -⟩ := P114.exists_high hs hν hd.2.1 hq (hqm.trans hms)
  have hX : Ma d (((x₀ - b0) / a0 : ℝ) : ℂ) = d'.2 := by
    rw [hma, mul_div_cancel₀ _ ha0.ne', sub_add_cancel, ← h1, hlab]
    simp [lab]
  have hX0 : (x₀ - b0) / a0 ≠ 0 := fun h => by
    rw [h, Complex.ofReal_zero, ma_zero, ← hx] at hX
    exact hd'.2.2 hX
  have hsw := swallowed hd hd' hx hg hg' hcut hcl (hT ▸ hT0) (hT ▸ hsame) hX0 hX
  rw [← hT] at hsw
  have hside := side_le_gap hd hg hstate.1 hstate.2 HA hs hν hq hqm hms hroot (hX.trans hlab) hsw
  -- just before the cut
  obtain ⟨a₁, ha₁, hnear⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' ht0).1
    (total_before hreg ht0 (show 0 < 2 * q by linarith))
  refine ⟨t, htl, ?_, a₁, ha₁, fun r har hrt hraw => ?_⟩
  · rw [hsplit]; exact (min_le_left _ _).trans hside
  have hr : (v.2.val r).1 + (v.2.val r).2 < ‖v.2.val t‖ + ‖Function.leftLim v.2.val t‖ + 2 * q := hnear ⟨har, hrt⟩
  have hcc := clock_continuous hM hI hL
  have hrc : (r : ℝ) < quantumClock 2 d g ch.time := hct ▸ NNReal.coe_lt_coe.2 hrt
  have hneT : (𝓝[<] ch.time).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hT0⟩
  have hltT : ∀ᶠ S in 𝓝[<] ch.time, S < ch.time := self_mem_nhdsWithin
  obtain ⟨S, hrS, hST⟩ := (((hcc.continuousAt.eventually (lt_mem_nhds hrc)).filter_mono
    nhdsWithin_le_nhds).and hltT).exists
  obtain ⟨t', hS⟩ := sameUntil_restrict hsame hST.le
  obtain ⟨H, -⟩ := commonPrefix_of_sameUntil hd hd' hx hg.tame hg'.tame hS
    (collar_of_near hd'.2.1 (region_before hd hd' hx hfair hg'.tame hcut hcl (hT ▸ hST) hS))
  have hclock : ∀ r ≤ S, quantumClock 2 d g r = quantumClock 2 d' g' (H.time r) :=
    fun r hr => H.clock hd hd' hTo hTo' hf 2 hr
  refine ⟨H.before_lifetime hclock hrS, (split_norm _).trans ?_⟩
  rw [← H.completed_total hclock hf hrS, ← hraw]
  exact hr.le

#print axioms comparison
end CriticalFK.P750
