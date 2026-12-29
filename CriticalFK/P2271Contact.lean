import CriticalFK.P228Avoid
import CriticalFK.P1860Cut

/-! P2271, part 1: **when the trunk of one critical cut meets a loop which it met first.** If the trunk point at time t lies on the loop which was cut off at time σ (upward jump of the side a), then t = σ, or σ < t and the side a
stays above the height of this point from σ to t, and reaches it at t (as value or as left limit). -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2271
open S07 P228

/-- What is used of one critical cut. -/
structure Exact (b : CriticalBranch) : Prop where
  regular : CornerRegular (branchPath b)
  contacts : ExactContacts b
  polarity : Polarity (branchPath b)
  simple : CompletedSimpleTrunk b
  jumps : JumpGeometry b
  matched : MatchedJumps b
  root : ∀ i c, b.exploration.offspring i = some c → b.exploration.geometry.trunk c.time = c.image 0
  start : b.exploration.geometry.trunk 0 ∈ b.parent.chart '' Metric.sphere (0 : ℂ) 1

variable {b : CriticalBranch}

theorem touched (H : Exact b) {k : ℕ} {c : S05.PinchDisk S05.D} (hk : b.exploration.offspring k = some c) (hpos : c.positive = true)
    {t : ℝ≥0} (ht : (t : ℝ≥0∞) < (branchPath b).1) {q : ℝ} (hq : q ∈ Icc 0 c.perimeter) (he : b.exploration.geometry.trunk t = c.image q) :
    t = c.time ∨ ∃ a, toBool a = c.side ∧ IsJump (branchPath b) (c.time,a) ∧ c.time < t ∧ 0 < q ∧ q < c.perimeter ∧
      (sidePath (branchPath b) a t = sideLeft (branchPath b) a c.time + q ∨ sideLeft (branchPath b) a t = sideLeft (branchPath b) a c.time + q) ∧
      ∀ s ∈ Ico c.time t, sideLeft (branchPath b) a c.time + q ≤ sidePath (branchPath b) a s := by
  by_cases hne : t = c.time
  · exact .inl hne
  right
  obtain ⟨a, ha, hj, hper, hp, hc⟩ := jump_child H.matched hk
  have hJ := (H.jumps k c hk).1
  have hT : b.exploration.geometry.trunk t ≠ b.exploration.geometry.trunk c.time := by
    intro e
    refine hne (H.simple.2 ⟨zero_le, ((P142.lt_life H.regular).1 ht).le⟩ ⟨zero_le, ((P142.lt_life H.regular).1 hj.2.1).le⟩ ?_)
    rwa [completedTrunk_before _ _ ht, completedTrunk_before _ _ hj.2.1]
  have q0 : 0 < q := lt_of_le_of_ne hq.1 fun e => hT (by rw [he, ← e, H.root k c hk])
  have q1 : q < c.perimeter := lt_of_le_of_ne hq.2 fun e => hT (by rw [he, e, ← hJ.2.2.1, H.root k c hk])
  have t0 : 0 < t := by
    refine pos_iff_ne_zero.2 fun e => ?_
    subst e
    exact disjoint_left.1 ((H.jumps k c hk).2 hpos) ⟨q, hq, he.symm⟩ H.start
  obtain ⟨b1, b2, b3⟩ := aperture_bounds H.regular hj
  obtain ⟨r, hr, hH⟩ := exists_label H.regular hj (q := q) ⟨q0, hper ▸ q1⟩
  have hr' : r ∈ Icc 0 (contourEnd (branchPath b) a) := ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hi := aperture_image H.regular hj hp hc hr hr'
  rw [hH, add_sub_cancel_left] at hi
  have hl : low (branchPath b) a c.time = sideLeft (branchPath b) a c.time :=
    min_eq_left (by have := hp.1 hpos; unfold sideJump at this; linarith)
  rw [hl] at hH
  have hb := P149.positive_tip_bounds H.regular a t0 ht
  have hw : IsTipCopy (branchPath b) t (occ _ a (contourBefore _ a t) ⟨by linarith [hb.1], by linarith [hb.2.1, hb.2.2]⟩) := ⟨ht, Or.inl rfl⟩
  have hwi := P149.occurrenceImage_positive_tip _ H.regular t0 _ hw
  have hcon := (H.contacts (occ _ a r hr') _).1 (hi.trans (he.symm.trans hwi.symm))
  obtain ⟨x, hx, hd⟩ := contact_tip H.regular H.polarity hw hcon
  have hxa : x.val.1 = a := hd.1.symm
  have hx2 := hx.2
  rw [hxa] at hx2
  have hba : contourBefore (branchPath b) a t ≤ contourAfter (branchPath b) a t := by
    rw [P142.contourBefore_eq, P142.contourAfter_eq]
    exact P142.B_le_A P142.Wc_nonneg P142.Wc_summable t
  have hv := P142.height_tips (a := a) H.regular hj.2.1
  have hvt := P142.height_tips (a := a) H.regular ht
  have hHu : occurrenceHeight (occ _ a r hr') = sideLeft (branchPath b) a c.time + q := hH
  have hlink := hd.2.2
  rw [hHu] at hlink
  change ∀ s ∈ Icc (min r x.val.2) (max r x.val.2), _ ≤ contourHeight _ a s at hlink
  have hlt : c.time < t := by
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exfalso
      have hA := after_lt_before (v := branchPath b) a hlt
      have hxr : x.val.2 ≤ contourBefore (branchPath b) a c.time := by rcases hx2 with h | h <;> rw [h] <;> linarith
      have := hlink _ ⟨(min_le_right _ _).trans hxr, hr.1.le.trans (le_max_left _ _)⟩
      rw [hv.1] at this
      linarith
    · exact hlt
  have hA := after_lt_before (v := branchPath b) a hlt
  have hxr : contourAfter (branchPath b) a c.time ≤ x.val.2 := by rcases hx2 with h | h <;> rw [h] <;> linarith
  have hrx : r ≤ x.val.2 := hr.2.le.trans hxr
  have hend : contourHeight (branchPath b) a x.val.2 = sideLeft (branchPath b) a c.time + q := by
    have := hd.2.1
    rw [hHu] at this
    rw [this]; unfold occurrenceHeight; rw [hxa]
  refine ⟨a, ha, hj, hlt, q0, q1, ?_, fun s hs => ?_⟩
  · rcases hx2 with h | h
    · right; rw [← hend, h, hvt.1]
    · left; rw [← hend, h, hvt.2]
  · rcases eq_or_lt_of_le hs.1 with e | e
    · subst e
      have := hlink _ ⟨(min_le_left _ _).trans hr.2.le, hxr.trans (le_max_right _ _)⟩
      rwa [hv.2] at this
    · have e' := hs.2
      have hs1 := (ENNReal.coe_lt_coe.2 e').trans ht
      have hsv := P142.height_tips (a := a) H.regular hs1
      have u1 := after_lt_before (v := branchPath b) a e
      have u2 := after_lt_before (v := branchPath b) a e'
      have u3 : contourBefore (branchPath b) a s ≤ contourAfter (branchPath b) a s := by
        rw [P142.contourBefore_eq, P142.contourAfter_eq]
        exact P142.B_le_A P142.Wc_nonneg P142.Wc_summable s
      have hxb : contourBefore (branchPath b) a t ≤ x.val.2 := by rcases hx2 with h | h <;> rw [h] <;> linarith
      have := hlink (contourAfter (branchPath b) a s) ⟨(min_le_left _ _).trans (by linarith [hr.2]), (by linarith : _ ≤ x.val.2).trans (le_max_right _ _)⟩
      rwa [hsv.2] at this

end CriticalFK.P2271
