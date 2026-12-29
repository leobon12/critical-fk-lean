import CriticalFK.P1904Rim
import CriticalFK.P228Avoid

/-! P2037, part 1 (deterministic): **a label of the rim is jumped over strictly.** If the trunk of a branch never visits the point y of the rim at the height u,
and y lies on the rim of no other disk than one which is cut off at the time T by a negative jump, then the side path jumps at T over the height u, and before T
it stays above u by a positive amount (`K13.Visit.Stays`). Proof: the first contour label after the source with height u is directly linked to the label u of the rim, so it has
the same image y (`ExactContacts`); it is not on the trunk, so it lies inside an aperture. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2037
open S07

theorem label_crossed {b : CriticalBranch} (hR : CornerRegular (branchPath b)) (hE : ExactContacts b) (hM : MatchedJumps b)
    {a : S07.Side} {u : ℝ} (hu : 0 < u) (hu1 : u < sidePath (branchPath b) a 0) {y : ℂ} (hy : b.parent.point (toBool a) u = y)
    (htr : ∀ t : ℝ≥0, (t : ℝ≥0∞) < (branchPath b).1 → b.exploration.geometry.trunk t ≠ y) {T : ℝ≥0}
    (hone : ∀ t a' c q, jumpComponent b t a' = some c → c.image q = y → t = T ∧ c.positive = false) :
    IsJump (branchPath b) (T, a) ∧ sideJump (branchPath b) a T < 0 ∧ sidePath (branchPath b) a T < u ∧
      u < sInf (sidePath (branchPath b) a '' Iio T) := by
  set v := branchPath b with hv
  have hm : 0 < sidePath v a 0 := hu.trans hu1
  have h1E : 1 < contourEnd v a := P142.one_lt_end hR
  have hC := P142.height_continuousOn (a := a) hR
  have hlow : ∀ s ≤ 1, contourHeight v a s = s * sidePath v a 0 := fun s hs => by simp [contourHeight, hs]
  -- the first label after the source with height at most u
  let S : Set ℝ := {s | s ∈ Icc 1 (contourEnd v a) ∧ contourHeight v a s ≤ u}
  have hS : IsCompact S := by
    have h2 : ContinuousOn (contourHeight v a) (Icc 1 (contourEnd v a)) := hC.mono (Icc_subset_Icc_left zero_le_one)
    exact isCompact_Icc.of_isClosed_subset (h2.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) fun s hs => hs.1
  obtain ⟨s₁, hs₁, hmin⟩ := hS.exists_isLeast ⟨contourEnd v a, ⟨h1E.le, le_rfl⟩, by rw [P142.height_end hR]; exact hu.le⟩
  have habove : ∀ s ∈ Ico 1 s₁, u < contourHeight v a s := fun s hs => by
    by_contra k
    exact absurd (hmin ⟨⟨hs.1, hs.2.le.trans hs₁.1.2⟩, not_lt.1 k⟩) (not_le.2 hs.2)
  have hs1 : 1 < s₁ := by
    refine lt_of_le_of_ne hs₁.1.1 fun e => ?_
    have := hs₁.2
    rw [← e, hlow 1 le_rfl, one_mul] at this
    linarith
  have hH : contourHeight v a s₁ = u := by
    refine le_antisymm hs₁.2 ?_
    have h2 : ContinuousWithinAt (contourHeight v a) (Ico 1 s₁) s₁ :=
      (hC s₁ ⟨by linarith, hs₁.1.2⟩).mono fun s hs => ⟨by linarith [hs.1], hs.2.le.trans hs₁.1.2⟩
    have h3 : (𝓝[Ico 1 s₁] s₁).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_Ico hs1.ne]; exact ⟨hs1.le, le_rfl⟩)
    exact ge_of_tendsto h2 (eventually_nhdsWithin_of_forall fun s hs => (habove s hs).le)
  have hsE : s₁ < contourEnd v a := lt_of_le_of_ne hs₁.1.2 fun e => by
    rw [e, P142.height_end hR] at hH; exact hu.ne hH
  -- it is linked to the label of the rim
  have h1 : u / sidePath v a 0 < 1 := (div_lt_one hm).2 hu1
  have h0 : 0 < u / sidePath v a 0 := div_pos hu hm
  have hH' : contourHeight v a (u / sidePath v a 0) = u := by rw [hlow _ h1.le, div_mul_cancel₀ _ hm.ne']
  have hi : occurrenceImage b (P228.occ v a s₁ ⟨by linarith, hs₁.1.2⟩) = y := by
    have ho : occurrenceImage b (P228.occ v a (u / sidePath v a 0) ⟨h0.le, by linarith⟩) = y := by
      rw [← hy]
      simp only [occurrenceImage, P228.occ, h1.le, ite_true]
      change b.parent.point (toBool a) (contourHeight v a (u / sidePath v a 0)) = _
      rw [hH']
    rw [← ho]
    refine (hE _ _).2 (.rel _ _ (.inl ⟨rfl, hH.trans hH'.symm, fun s hs => ?_⟩))
    change contourHeight v a s₁ ≤ contourHeight v a s
    change s ∈ Icc (min s₁ (u / sidePath v a 0)) (max s₁ (u / sidePath v a 0)) at hs
    rw [min_eq_right (h1.trans hs1).le, max_eq_left (h1.trans hs1).le] at hs
    rw [hH]
    rcases le_or_gt s 1 with h | h
    · rw [hlow s h]; exact (div_le_iff₀ hm).1 hs.1
    · rcases hs.2.eq_or_lt with e | e
      · rw [e, hH]
      · exact (habove s ⟨h.le, e⟩).le
  -- it lies inside the aperture at T
  have hlife := P149.contourTime_before_lifetime hR hs1 hsE
  set t := contourTime v a s₁ with ht
  have hin : contourBefore v a t < s₁ ∧ s₁ < contourAfter v a t := by
    by_contra k
    refine htr t hlife ?_
    rw [← hi]
    simp only [occurrenceImage, P228.occ, ← hv, hs1.not_ge, hsE.not_ge, ite_false, ← ht, k]
  have hj : IsJump v (t, a) := by
    have h2 := hin.1.trans hin.2
    rw [P142.contourBefore_eq, P142.contourAfter_eq] at h2
    exact (P142.jump_iff (v := v) (a := a) P142.dur_pos P142.dur_summable t).1 h2
  obtain ⟨c, hc⟩ := P229.component_some hM hj
  obtain ⟨-, -, hpos⟩ := P229.component_jump hM hc
  obtain ⟨e, hneg⟩ := hone t a c (contourHeight v a s₁ - (if c.positive then sideLeft v a t else sidePath v a t)) hc (by
    rw [← hi]
    simp only [occurrenceImage, P228.occ, ← hv, hs1.not_ge, hsE.not_ge, ite_false, ← ht, hin, and_self, ite_true, hc])
  have hJ : sideJump v a t < 0 := by
    refine lt_of_le_of_ne (not_lt.1 fun k => ?_) hj.2.2
    rw [hpos.2 k] at hneg; exact absurd hneg (by simp)
  rw [← e]
  have hW : 0 < contourAfter v a t - contourBefore v a t := sub_pos.2 (hin.1.trans hin.2)
  refine ⟨hj, hJ, ?_, ?_⟩
  · -- strictly inside a falling aperture
    let r := (s₁ - contourBefore v a t) / (contourAfter v a t - contourBefore v a t)
    have hr0 : 0 < r := div_pos (sub_pos.2 hin.1) hW
    have hr1 : r < 1 := (div_lt_one hW).2 (by linarith [hin.2])
    have h2 := P228.height_param (a := a) hR hlife (r := r) ⟨hr0.le, hr1.le⟩
    have h3 : (1 - r) * contourBefore v a t + r * contourAfter v a t = s₁ := by
      have : r * (contourAfter v a t - contourBefore v a t) = s₁ - contourBefore v a t := div_mul_cancel₀ _ hW.ne'
      linarith
    rw [h3, hH] at h2
    have h4 : sidePath v a t - sideLeft v a t < 0 := hJ
    rw [h2]; nlinarith
  · -- before T the height stays away from u
    have h2 : 1 < contourBefore v a t := (P228.aperture_bounds hR hj).1
    obtain ⟨s₂, hs₂, hle⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := contourBefore v a t)).exists_isMinOn ⟨1, le_rfl, h2.le⟩
      (hC.mono fun s hs => ⟨by linarith [hs.1], hs.2.trans (hin.1.le.trans hs₁.1.2)⟩)
    refine (habove s₂ ⟨hs₂.1, hs₂.2.trans_lt hin.1⟩).trans_le (le_csInf ⟨_, 0, hj.1, rfl⟩ ?_)
    rintro _ ⟨r, hr, rfl⟩
    have hr' : (r : ℝ≥0∞) < v.1 := (ENNReal.coe_lt_coe.2 hr).trans hlife
    rw [← (P142.height_tips (a := a) hR hr').2]
    have h3 := P228.after_lt_before (v := v) a hr
    refine hle ⟨?_, h3.le⟩
    rcases eq_or_ne r 0 with rfl | h0'
    · rw [P142.contourAfter_eq]
      exact (by have := P142.one_add_le_B (s := P142.ST v) (P142.Wc_nonneg (v := v) (a := a)) 0
                have h4 := P142.B_le_A (w := P142.Wc v a) (s := P142.ST v) P142.Wc_nonneg P142.Wc_summable 0
                simp only [NNReal.coe_zero, add_zero] at this; linarith)
    · have := P149.positive_tip_bounds hR a (pos_iff_ne_zero.2 h0') hr'
      linarith [this.1, this.2.1]

end CriticalFK.P2037
