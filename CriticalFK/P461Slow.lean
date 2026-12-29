import CriticalFK.P461Good

/-! P461, part 5: the full path in slow time is continuous and tends to infinity. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric IGBlueprint Complex
open scoped NNReal Uniformity
namespace CriticalFK.P461
open S05 S44

/-- A number moved into `[0,1]`. -/
def clamp (x : ℝ) : ℝ := max 0 (min x 1)
theorem continuous_clamp : Continuous clamp := by unfold clamp; fun_prop
theorem clamp_mem (x : ℝ) : clamp x ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
theorem clamp_of_mem {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : clamp x = x := by
  unfold clamp; rw [min_eq_left hx.2, max_eq_right hx.1]
theorem clamp_of_le {x : ℝ} (hx : x ≤ 0) : clamp x = 0 := max_eq_left ((min_le_left _ _).trans hx)
theorem clamp_of_ge {x : ℝ} (hx : 1 ≤ x) : clamp x = 1 := by unfold clamp; rw [min_eq_right hx, max_eq_right zero_le_one]

/-- The part of the path which the loop `n` adds to the trunk. -/
def bump (h : HField) (n : ℕ) (r : ℝ≥0) : ℂ :=
  loopRun h n (clamp ((r - tS h n) / pauseLen n)) - trunkAt h (contact h n)

namespace Good
variable {h : HField} (H : Good h)
include H

theorem continuous_bump {n : ℕ} (hn : Met h n) : Continuous (bump h n) :=
  ((H.loopRun_continuous hn).comp (continuous_clamp.comp (by fun_prop))).sub continuous_const

theorem bump_off {n : ℕ} (hn : Met h n) {r : ℝ≥0} (hr : slowTrunk h r ≠ contact h n) : bump h n r = 0 := by
  have hp := pauseLen_pos n
  have h1 : r ∉ Icc (tS h n) (tE h n) := fun h1 => hr (mem_tour_iff.1 h1)
  rw [mem_Icc, not_and_or, not_le, not_le] at h1
  rcases h1 with h1 | h1
  · have h2 : (r : ℝ) - tS h n ≤ 0 := sub_nonpos.2 (NNReal.coe_le_coe.2 h1.le)
    rw [bump, clamp_of_le (div_nonpos_of_nonpos_of_nonneg h2 hp.le), H.loopRun_zero hn, sub_self]
  · have h2 : pauseLen n ≤ (r : ℝ) - tS h n := by
      have := NNReal.coe_lt_coe.2 h1
      rw [tE_eq H.sep hn] at this; linarith
    rw [bump, clamp_of_ge ((one_le_div hp).2 h2), H.loopRun_one hn, sub_self]

theorem tour_param {n : ℕ} (hn : Met h n) {r : ℝ≥0} (hr : r ∈ Icc (tS h n) (tE h n)) :
    ((r : ℝ) - tS h n) / pauseLen n ∈ Icc (0 : ℝ) 1 := by
  have hp := pauseLen_pos n
  have h1 := NNReal.coe_le_coe.2 hr.1
  have h2 := NNReal.coe_le_coe.2 hr.2
  rw [tE_eq H.sep hn] at h2
  exact ⟨div_nonneg (by linarith) hp.le, (div_le_one hp).2 (by linarith)⟩

theorem slow_bump {n : ℕ} (hn : Met h n) {r : ℝ≥0} (hr : slowTrunk h r = contact h n) :
    slow h r = trunkAt h (slowTrunk h r) + bump h n r := by
  have h1 := mem_tour_iff.2 hr
  rw [slow_tour H.sep hn h1, bump, clamp_of_mem (H.tour_param hn h1), hr]; ring

theorem slow_mem_ring {n : ℕ} (hn : Met h n) {r : ℝ≥0} (hr : slowTrunk h r = contact h n) : slow h r ∈ ring h n := by
  rw [slow_tour H.sep hn (mem_tour_iff.2 hr)]
  exact H.loopRun_mem hn _

omit H in
/-- At each time the path is on the trunk, or on the loop at whose contact the trunk waits. -/
theorem slow_cases {h : HField} (r : ℝ≥0) : slow h r = trunkAt h (slowTrunk h r) ∨ ∃ n, Met h n ∧ slowTrunk h r = contact h n := by
  by_cases h1 : ∃ n, Met h n ∧ slowTrunk h r = contact h n
  · exact Or.inr h1
  · push Not at h1
    exact Or.inl (slow_off fun n hn => (h1 n hn).symm)

theorem isBounded_ring {n : ℕ} (hn : Met h n) : Bornology.IsBounded (closure (filling h n)) :=
  (H.jor n hn).isCompact_closure.isBounded

theorem dist_ring_le {n : ℕ} (hn : Met h n) {z w : ℂ} (hz : z ∈ ring h n) (hw : w ∈ ring h n) :
    dist z w ≤ diam (closure (filling h n)) :=
  dist_le_diam_of_mem (H.isBounded_ring hn) (ring_sub hz) (ring_sub hw)

theorem slow_continuous : Continuous (slow h) := by
  refine continuous_of_locally_uniform_approx_of_continuousAt fun r0 V hV => ?_
  obtain ⟨ε, hε, hεV⟩ := Metric.mem_uniformity_dist.1 hV
  have hcT : Continuous fun r => trunkAt h (slowTrunk h r) := H.cont.comp slowTrunk_continuous
  set R := ‖trunkAt h (slowTrunk h r0)‖ + 1 with hR
  set E := H.fin R (ε / 2) (half_pos hε) with hE
  refine ⟨{r | ‖trunkAt h (slowTrunk h r)‖ < R}, (isOpen_lt hcT.norm continuous_const).mem_nhds
    (show ‖trunkAt h (slowTrunk h r0)‖ < R from lt_add_one _),
    fun r => trunkAt h (slowTrunk h r) + ∑ n ∈ E.toFinset, bump h n r, ?_, fun r hr => ?_⟩
  · refine (hcT.add (continuous_finsetSum _ fun n hn => ?_)).continuousAt
    exact H.continuous_bump (E.mem_toFinset.1 hn).1
  · apply hεV
    show dist (slow h r) (trunkAt h (slowTrunk h r) + ∑ n ∈ E.toFinset, bump h n r) < ε
    rcases slow_cases r with h1 | ⟨n, hn, hr1⟩
    · by_cases h2 : ∃ n, Met h n ∧ slowTrunk h r = contact h n
      · obtain ⟨n, hn, hr1⟩ := h2
        have hb : bump h n r = 0 := by
          have := H.slow_bump hn hr1
          rw [h1] at this; exact (left_eq_add.1 this)
        rw [Finset.sum_eq_zero fun m hm => ?_, add_zero, h1, dist_self]
        · exact hε
        · by_cases hmn : m = n
          · rw [hmn, hb]
          · exact H.bump_off (E.mem_toFinset.1 hm).1 fun he => hmn (H.sep _ _ (E.mem_toFinset.1 hm).1 hn (he.symm.trans hr1))
      · push Not at h2
        rw [Finset.sum_eq_zero fun m hm => H.bump_off (E.mem_toFinset.1 hm).1 (h2 m (E.mem_toFinset.1 hm).1), add_zero, h1, dist_self]
        exact hε
    · have hoff : ∀ m ∈ E.toFinset, m ≠ n → bump h m r = 0 := fun m hm hmn =>
        H.bump_off (E.mem_toFinset.1 hm).1 fun he => hmn (H.sep _ _ (E.mem_toFinset.1 hm).1 hn (he.symm.trans hr1))
      by_cases hnE : n ∈ E.toFinset
      · rw [Finset.sum_eq_single_of_mem n hnE hoff, H.slow_bump hn hr1, dist_self]
        exact hε
      · rw [Finset.sum_eq_zero fun m hm => hoff m hm fun he => hnE (he ▸ hm), add_zero]
        have h3 : diam (closure (filling h n)) ≤ ε / 2 := by
          by_contra h4
          refine hnE (E.mem_toFinset.2 ⟨hn, ⟨_, ring_sub (H.contact_mem hn), ?_⟩, not_le.1 h4⟩)
          rw [← hr1]
          exact mem_closedBall_zero_iff.2 (le_of_lt hr)
        refine ((H.dist_ring_le hn (H.slow_mem_ring hn hr1) ?_).trans h3).trans_lt (half_lt_self hε)
        rw [hr1]; exact H.contact_mem hn

theorem slow_im (r : ℝ≥0) : 0 ≤ (slow h r).im := by
  rcases slow_cases r with h1 | ⟨n, hn, hr1⟩
  · rw [h1]; exact H.im _
  · exact le_of_lt (H.pos n hn (ring_sub (H.slow_mem_ring hn hr1)))

theorem slow_tE {n : ℕ} (hn : Met h n) : slow h (tE h n) = trunkAt h (contact h n) := by
  rw [slow_tour H.sep hn ⟨(tS_lt_tE H.sep hn).le, le_rfl⟩, tE_eq H.sep hn, add_sub_cancel_left,
    div_self (pauseLen_pos n).ne', H.loopRun_one hn]

theorem slow_sB (u : ℝ≥0) : slow h (sB h u) = trunkAt h u := by
  by_cases h1 : ∃ n, Met h n ∧ contact h n = u
  · obtain ⟨n, hn, rfl⟩ := h1
    rw [slow_tour H.sep hn (r := sB h (contact h n)) ⟨le_rfl, (tS_lt_tE H.sep hn).le⟩]
    have : ((sB h (contact h n) : ℝ) - tS h n) / pauseLen n = 0 := by rw [show tS h n = sB h (contact h n) from rfl, sub_self, zero_div]
    rw [this, H.loopRun_zero hn]
  · push Not at h1
    rw [slow_off (r := sB h u) (by rwa [slowTrunk_sB]), slowTrunk_sB]

theorem slow_zero : slow h 0 = 0 := by
  have := H.slow_sB 0
  rwa [sB_zero, H.zero] at this

theorem slow_tendsto : Tendsto (fun r => ‖slow h r‖) atTop atTop := by
  refine tendsto_atTop.2 fun R => ?_
  set E := H.fin R 1 one_pos with hE
  have h1 := slowTrunk_tendsto (h := h) |>.eventually (tendsto_atTop.1 H.tend (R + 1))
  have h2 : ∀ᶠ r in atTop, ∀ n ∈ E.toFinset, contact h n < slowTrunk h r :=
    (Finset.eventually_all _).2 fun n _ => slowTrunk_tendsto.eventually_gt_atTop _
  filter_upwards [h1, h2] with r hr1 hr2
  rcases slow_cases r with h3 | ⟨n, hn, h3⟩
  · rw [h3]; linarith
  · by_contra h4
    have h5 := H.slow_mem_ring hn h3
    by_cases h6 : diam (closure (filling h n)) ≤ 1
    · have h7 := (H.dist_ring_le hn (H.contact_mem hn) h5).trans h6
      rw [← h3, dist_eq_norm] at h7
      have h8 := norm_sub_norm_le (trunkAt h (slowTrunk h r)) (slow h r)
      linarith [not_le.1 h4]
    · exact (hr2 n (E.mem_toFinset.2 ⟨hn, ⟨_, ring_sub h5, mem_closedBall_zero_iff.2 (not_le.1 h4).le⟩, not_le.1 h6⟩)).ne' h3

end Good
end CriticalFK.P461
