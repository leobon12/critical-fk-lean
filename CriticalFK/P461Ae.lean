import CriticalFK.P461Slow
import IGBlueprint.Lib.ExtYuLeft
import IGBlueprint.Lib.N1_1Access

/-! P461, part 6: the facts hold almost surely; `Q13_slow`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric IGBlueprint Complex
open scoped NNReal
namespace CriticalFK.P461
open S05 S44

theorem one_sub_ne {w : ℂ} (hw : ‖w‖ < 1) : (1 : ℂ) - w ≠ 0 := fun h0 => by
  rw [← sub_eq_zero.1 h0, norm_one] at hw; exact lt_irrefl _ hw

theorem toHalf_sub {w v : ℂ} (hw : ‖w‖ < 1) (hv : ‖v‖ < 1) :
    toHalf w - toHalf v = 4 * I * (w - v) / ((1 - w) * (1 - v)) := by
  have h1 := one_sub_ne hw
  have h2 := one_sub_ne hv
  unfold toHalf
  field_simp
  ring

theorem toHalf_norm {w : ℂ} (hw : ‖w‖ < 1) : ‖1 - w‖ * ‖toHalf w + 2 * I‖ = 4 := by
  have h1 := one_sub_ne hw
  rw [← norm_mul]
  have : (1 - w) * (toHalf w + 2 * I) = 4 * I := by unfold toHalf; field_simp; ring
  rw [this]; simp

theorem toHalf_im {w : ℂ} (hw : ‖w‖ < 1) : 0 < (toHalf w).im := by
  have h1 : 0 < normSq (1 - w) := normSq_pos.2 (one_sub_ne hw)
  have h2 : (toHalf w).im = 2 * (1 - normSq w) / normSq (1 - w) := by
    unfold toHalf
    rw [Complex.div_im]
    simp only [normSq_apply, mul_re, mul_im, add_re, add_im, sub_re, sub_im, one_re, one_im, I_re, I_im, re_ofNat, im_ofNat]
    ring
  rw [h2]
  have h3 : normSq w < 1 := by
    rw [normSq_eq_norm_sq]; nlinarith [norm_nonneg w]
  exact div_pos (by linarith) h1

theorem toHalf_diff : DifferentiableOn ℂ toHalf (ball 0 1) := fun w hw => by
  have h1 := one_sub_ne (mem_ball_zero_iff.1 hw)
  unfold toHalf
  exact (DifferentiableAt.div (by fun_prop) (by fun_prop) h1).differentiableWithinAt

theorem toHalf_inj : InjOn toHalf (ball 0 1) := fun w hw v hv he => by
  have h1 := one_sub_ne (mem_ball_zero_iff.1 hw)
  have h2 := one_sub_ne (mem_ball_zero_iff.1 hv)
  have h3 := toHalf_sub (mem_ball_zero_iff.1 hw) (mem_ball_zero_iff.1 hv)
  rw [he, sub_self, eq_comm, div_eq_zero_iff] at h3
  rcases h3 with h3 | h3
  · rcases mul_eq_zero.1 h3 with h4 | h4
    · exact absurd h4 (mul_ne_zero (by norm_num) I_ne_zero)
    · exact sub_eq_zero.1 h4
  · exact absurd h3 (mul_ne_zero h1 h2)

theorem Jor.toHalf {U : Set ℂ} {φ : ℂ → ℂ} (h : Jor U φ) (hD : closure U ⊆ IGBlueprint.D) :
    Jor (S44.toHalf '' U) (S44.toHalf ∘ φ) := by
  have hm : MapsTo φ (closedBall 0 1) (ball 0 1) := fun z hz => hD (h.closure_eq ▸ mem_image_of_mem φ hz)
  exact ⟨toHalf_diff.continuousOn.comp h.cont hm, toHalf_inj.comp h.inj hm,
    toHalf_diff.comp h.diff (hm.mono_left ball_subset_closedBall), by rw [image_comp, h.img]⟩

theorem closure_toHalf {U : Set ℂ} {φ : ℂ → ℂ} (h : Jor U φ) (hD : closure U ⊆ IGBlueprint.D) :
    closure (S44.toHalf '' U) = S44.toHalf '' closure U := by
  rw [(h.toHalf hD).closure_eq, h.closure_eq, image_comp]

theorem small_toHalf {R ε : ℝ} (hR : 0 ≤ R) {U : Set ℂ} (hb : Bornology.IsBounded U) (hD : closure U ⊆ IGBlueprint.D)
    (hU : diam U ≤ min (2 / (R + 2)) (ε / (R + 2) ^ 2)) (hε : 0 ≤ ε)
    (hm : (S44.toHalf '' closure U ∩ closedBall 0 R).Nonempty) : diam (S44.toHalf '' closure U) ≤ ε := by
  obtain ⟨_, ⟨w0, hw0, rfl⟩, hw0R⟩ := hm
  have hn : ∀ w ∈ closure U, ‖w‖ < 1 := fun w hw => mem_ball_zero_iff.1 (hD hw)
  have hd : ∀ w ∈ closure U, ∀ v ∈ closure U, ‖w - v‖ ≤ diam U := fun w hw v hv => by
    rw [← dist_eq_norm, ← diam_closure]; exact dist_le_diam_of_mem hb.closure hw hv
  have hR2 : 0 < R + 2 := by linarith
  have h0 : 4 / (R + 2) ≤ ‖1 - w0‖ := by
    have h1 := toHalf_norm (hn w0 hw0)
    have h2 : ‖S44.toHalf w0 + 2 * I‖ ≤ R + 2 := by
      refine (norm_add_le _ _).trans (add_le_add (mem_closedBall_zero_iff.1 hw0R) (by simp))
    rw [div_le_iff₀ hR2, ← h1]
    exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
  have h1 : ∀ w ∈ closure U, 2 / (R + 2) ≤ ‖1 - w‖ := fun w hw => by
    have h2 := (hd w hw w0 hw0).trans (hU.trans (min_le_left _ _))
    have h3 : ‖1 - w0‖ ≤ ‖1 - w‖ + ‖w - w0‖ := by
      have : (1 : ℂ) - w0 = (1 - w) + (w - w0) := by ring
      rw [this]; exact norm_add_le _ _
    have h4 : 4 / (R + 2) = 2 / (R + 2) + 2 / (R + 2) := by ring
    linarith
  refine diam_le_of_forall_dist_le hε ?_
  rintro _ ⟨w, hw, rfl⟩ _ ⟨v, hv, rfl⟩
  have hpos : 0 < 2 / (R + 2) := by positivity
  rw [dist_eq_norm, toHalf_sub (hn w hw) (hn v hv), norm_div, norm_mul, norm_mul, norm_mul, norm_I, mul_one,
    div_le_iff₀ (mul_pos (hpos.trans_le (h1 w hw)) (hpos.trans_le (h1 v hv)))]
  have h5 : ‖w - v‖ ≤ ε / (R + 2) ^ 2 := (hd w hw v hv).trans (hU.trans (min_le_right _ _))
  have h6 : 2 / (R + 2) * (2 / (R + 2)) ≤ ‖1 - w‖ * ‖1 - v‖ := mul_le_mul (h1 w hw) (h1 v hv) hpos.le (norm_nonneg _)
  calc ‖(4 : ℂ)‖ * ‖w - v‖ ≤ 4 * (ε / (R + 2) ^ 2) := by
        have : ‖(4 : ℂ)‖ = 4 := by simp
        rw [this]; linarith
    _ = ε * (2 / (R + 2) * (2 / (R + 2))) := by rw [div_mul_div_comm, ← pow_two (R + 2)]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h6 hε

/-- **The facts hold for almost every field.** -/
theorem ae_good (h1 : Q13_trunk) (h2 : Q13_loops) (h3 : Q13_meet) : ∀ᵐ h ∂zeroLaw, Good h := by
  filter_upwards [h1.2.2.2, h2.2, h3] with h ⟨_, _, hc, hi, h0, him, hp, hr⟩ ⟨_, hcell, hdis, hfin⟩ ⟨hoff, _, hthin⟩
  have hD : ∀ n, Met h n → closure (points (S10.cell dWin (loopLayer h) n)) ⊆ IGBlueprint.D := fun n hn => (hcell n hn.1).2.2
  have hJ : ∀ n, Met h n → ∃ φ, Jor (points (S10.cell dWin (loopLayer h) n)) φ := fun n hn => exists_jor _ (hcell n hn.1).2.1
  have hcl : ∀ n, Met h n → closure (filling h n) = S44.toHalf '' closure (points (S10.cell dWin (loopLayer h) n)) := fun n hn => by
    obtain ⟨φ, hφ⟩ := hJ n hn
    exact closure_toHalf hφ (hD n hn)
  refine ⟨hc, hi, h0, him, Lib.ExtYu.tendsto_norm_atTop_of_pole hp, hr, fun n hn => ?_, fun n hn => ?_, fun n m hn hm hnm => ?_,
    fun R ε hε => ?_, fun n hn => hoff n hn.1, fun n hn => hthin n hn.1⟩
  · obtain ⟨φ, hφ⟩ := hJ n hn
    exact jor_componentChart (hφ.toHalf (hD n hn))
  · rw [hcl n hn]
    rintro _ ⟨w, hw, rfl⟩
    exact toHalf_im (mem_ball_zero_iff.1 (hD n hn hw))
  · rw [hcl n hn, hcl m hm, disjoint_left]
    rintro _ ⟨w, hw, rfl⟩ ⟨v, hv, he⟩
    have := toHalf_inj (hD m hm hv) (hD n hn hw) he
    exact disjoint_left.1 (hdis n m hn.1 hm.1 hnm) hw (this ▸ hv)
  · have hR : 0 ≤ max R 0 := le_max_right _ _
    refine (hfin (min (2 / (max R 0 + 2)) (ε / (max R 0 + 2) ^ 2)) (lt_min (by positivity) (by positivity))).subset ?_
    rintro n ⟨hn, hm, hd⟩
    refine ⟨hn.1, not_le.1 fun hle => not_le.2 hd ?_⟩
    rw [hcl n hn] at hm ⊢
    obtain ⟨φ, hφ⟩ := hJ n hn
    exact small_toHalf hR hφ.isBounded (hD n hn) hle hε.le
      (hm.mono (inter_subset_inter_right _ (closedBall_subset_closedBall (le_max_left _ _))))

/-- **Q13, the full path in slow time.** -/
theorem Q13_slow_of (h1 : S44.Q13_trunk) (h2 : S44.Q13_loops) (h3 : S44.Q13_meet) : S44.Q13_slow := by
  filter_upwards [ae_good h1 h2 h3] with h H
  exact ⟨H.slow_continuous, H.slow_zero, H.slow_im, Lib.N1_1.tendsto_pole_of_norm H.slow_tendsto, slowTrunk_continuous,
    fun n hn => ⟨H.contact_pos hn, H.contact_mem hn, H.loopRun_zero hn, (H.loopRun_one hn).trans (H.loopRun_zero hn).symm,
      H.loopRun_injOn hn, H.loopRun_image hn, fun _ hz => H.loopRun_winds hn hz⟩⟩

end CriticalFK.P461
