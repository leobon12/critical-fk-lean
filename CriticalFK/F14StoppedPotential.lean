import CriticalFK.F14OneStepPair
import CriticalFK.F14PointedBound

namespace CriticalFK.F14
open scoped ENNReal

noncomputable def segmentChildMoment (p t s : ℕ) (W : ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' d, diskMass s d *
    ((runSegment p t d).fillings.map (fun e => W e.perimeter)).sum

theorem segmentChildMoment_zero (hf : ∀ p, partition p < ⊤)
    (p s : ℕ) (W : ℕ → ℝ≥0∞) : segmentChildMoment p 0 s W = W s := by
  simpa only [segmentChildMoment, runSegment, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero] using diskMass_perimeter_test hf s W

theorem segmentChildMoment_succ (hf : ∀ p, partition p < ⊤)
    (p t s : ℕ) (W : ℕ → ℝ≥0∞) :
    segmentChildMoment p (t + 1) s W =
      if InBand p s ∧ 0 < s then
        ∑' a, oneStepMass s a *
          (W a.child + segmentChildMoment p t (a.next s) W)
      else W s := by
  by_cases hs : InBand p s ∧ 0 < s
  · rw [if_pos hs]
    calc
      _ = ∑' d, diskMass s d * (W d.detached.perimeter +
          ((runSegment p t d.retained).fillings.map (fun e => W e.perimeter)).sum) := by
        apply tsum_congr
        intro d
        by_cases hz : diskMass s d = 0
        · simp [hz]
        · have hper := (diskMass_ne_zero hz).2
          have hn : d ≠ .point := by
            intro he
            rw [he, DiskCode.perimeter] at hper
            omega
          simp [runSegment, hper, hs.1, hn, SegmentOutput.prepend]
      _ = _ := by
        rw [oneStep_two_moments hf s hs.2 (fun d => W d.perimeter)
          (fun d => ((runSegment p t d).fillings.map (fun e => W e.perimeter)).sum)]
        simp only [diskMass_perimeter_test hf, segmentChildMoment]
  · rw [if_neg hs]
    calc
      _ = ∑' d, diskMass s d * W d.perimeter := by
        apply tsum_congr
        intro d
        by_cases hz : diskMass s d = 0
        · simp [hz]
        · obtain ⟨hd, hper⟩ := diskMass_ne_zero hz
          have hn : ¬ (InBand p d.perimeter ∧ d ≠ .point) := by
            intro h
            apply hs
            refine ⟨by simpa [hper] using h.1, ?_⟩
            by_contra hpos
            have he := wellFormed_zero_perimeter d hd (by omega)
            exact h.2 he
          simp [runSegment, hn]
      _ = W s := diskMass_perimeter_test hf s W

/-- The band restriction applies only to pre-step states; overshoots are retained. -/
theorem segmentChildMoment_le_pow (hf : ∀ p, partition p < ⊤)
    (p : ℕ) (W : ℕ → ℝ≥0∞) (B : ℝ≥0∞) (hB : 1 ≤ B)
    (hstep : ∀ s, InBand p s → 0 < s →
      (∑' a, oneStepMass s a * (W a.child + W (a.next s))) ≤ B * W s)
    (t s : ℕ) : segmentChildMoment p t s W ≤ B ^ t * W s := by
  induction t generalizing s with
  | zero => simp [segmentChildMoment_zero hf]
  | succ t ih =>
    rw [segmentChildMoment_succ hf]
    have hpow : (1 : ℝ≥0∞) ≤ B ^ t := one_le_pow₀ hB
    split_ifs with hs
    · calc
        _ ≤ ∑' a, oneStepMass s a * (B ^ t * (W a.child + W (a.next s))) := by
          apply ENNReal.tsum_le_tsum
          intro a
          apply mul_le_mul_of_nonneg_left _ bot_le
          rw [mul_add]
          have hh : W a.child ≤ B ^ t * W a.child := by
            simpa using mul_le_mul_of_nonneg_right hpow (show 0 ≤ W a.child from bot_le)
          exact add_le_add hh (ih _)
        _ = B ^ t * (∑' a, oneStepMass s a * (W a.child + W (a.next s))) := by
          simp only [mul_left_comm (oneStepMass s _), ENNReal.tsum_mul_left]
        _ ≤ B ^ t * (B * W s) :=
          mul_le_mul_of_nonneg_left (hstep s hs.1 hs.2) bot_le
        _ = B ^ (t + 1) * W s := by rw [pow_succ, mul_assoc]
    · have hh : (1 : ℝ≥0∞) ≤ B ^ (t + 1) := one_le_pow₀ hB
      simpa using mul_le_mul_of_nonneg_right hh (show 0 ≤ W s from bot_le)

theorem segmentChildMoment_le_exp (hf : ∀ p, partition p < ⊤)
    (p : ℕ) (W : ℕ → ℝ≥0∞) (δ : ℝ) (hδ : 0 ≤ δ)
    (hstep : ∀ s, InBand p s → 0 < s →
      (∑' a, oneStepMass s a * (W a.child + W (a.next s))) ≤
        ENNReal.ofReal (1 + δ) * W s) (t s : ℕ) :
    segmentChildMoment p t s W ≤ ENNReal.ofReal (Real.exp (t * δ)) * W s := by
  have hb : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 + δ) := by
    exact_mod_cast ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ 1 + δ by linarith)
  apply (segmentChildMoment_le_pow hf p W _ hb hstep t s).trans
  apply mul_le_mul_of_nonneg_right _ bot_le
  rw [← ENNReal.ofReal_pow (by linarith : 0 ≤ 1 + δ)]
  apply ENNReal.ofReal_le_ofReal
  calc
    (1 + δ) ^ t ≤ (Real.exp δ) ^ t :=
      pow_le_pow_left₀ (by linarith) (by simpa [add_comm] using Real.add_one_le_exp δ) t
    _ = Real.exp (t * δ) := (Real.exp_nat_mul δ t).symm

end CriticalFK.F14
