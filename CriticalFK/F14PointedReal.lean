import CriticalFK.F14PointedRecursion
import CriticalFK.F14ExponentialBounds

namespace CriticalFK.F14
open scoped ENNReal

lemma detached_sum_le_one (s : ℕ) (hs : 0 < s) : (∑' a, detachedCoefficient s a) ≤ 1 := by
  rw [← retained_detached_sum s hs]
  exact le_add_right le_rfl

lemma coefficient_bounded_test {ι : Type*} (w : ι → ℝ≥0∞) (hw : (∑' a, w a) ≤ 1)
    (g : ι → ℝ) (hg : ∀ a, 0 ≤ g a ∧ g a ≤ 1) :
    Summable (fun a => (w a).toReal * g a) ∧
    (∑' a, (w a).toReal * g a) = (∑' a, w a * ENNReal.ofReal (g a)).toReal ∧
    (∑' a, (w a).toReal * g a) ≤ 1 := by
  have hb : (∑' a, w a * ENNReal.ofReal (g a)) ≤ 1 := by
    apply le_trans _ hw
    apply ENNReal.tsum_le_tsum
    intro a
    simpa using mul_le_mul_of_nonneg_left (show ENNReal.ofReal (g a) ≤ 1 by
      exact_mod_cast ENNReal.ofReal_le_ofReal (hg a).2) (show 0 ≤ w a from zero_le)
  have hfin := ne_top_of_le_ne_top (by simp : (1 : ℝ≥0∞) ≠ ⊤) hb
  have h : HasSum (fun a => (w a).toReal * g a)
      (∑' a, w a * ENNReal.ofReal (g a)).toReal := by
    have hh := ENNReal.hasSum_toReal hfin
    rw [← ENNReal.tsum_toReal_eq (fun a => ENNReal.ne_top_of_tsum_ne_top hfin a)] at hh
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hg _).1] using hh
  refine ⟨h.summable, h.tsum_eq, ?_⟩
  rw [h.tsum_eq]
  simpa using ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ⊤) hb

lemma pointedSegmentMoment_real_succ (p t s : ℕ) (g : ℕ → ℝ)
    (hg : ∀ q, 0 ≤ g q ∧ g q ≤ 1) :
    (pointedSegmentMoment p (t + 1) s (fun q => ENNReal.ofReal (g q))).toReal =
      if InBand p s ∧ 0 < s then
        (∑' a, (detachedCoefficient s a).toReal * g a.child) +
        ∑' a, (retainedCoefficient s a).toReal *
          (pointedSegmentMoment p t (a.next s) (fun q => ENNReal.ofReal (g q))).toReal
      else g s := by
  have hg' (q : ℕ) : ENNReal.ofReal (g q) ≤ 1 := by
    simpa using ENNReal.ofReal_le_ofReal (hg q).2
  have hm (q : ℕ) := pointedSegmentMoment_le_one p t q _ hg'
  have hmf (q : ℕ) := ne_top_of_le_ne_top (by simp : (1 : ℝ≥0∞) ≠ ⊤) (hm q)
  rw [pointedSegmentMoment_succ]
  split_ifs with hs
  · have hd := coefficient_bounded_test (detachedCoefficient s) (detached_sum_le_one s hs.2)
      (fun a => g a.child) (fun a => hg a.child)
    have hr := coefficient_bounded_test (retainedCoefficient s) (retained_sum_le_one s hs.2)
      (fun a => (pointedSegmentMoment p t (a.next s) (fun q => ENNReal.ofReal (g q))).toReal)
      (fun a => ⟨ENNReal.toReal_nonneg, by
        simpa using ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ⊤) (hm (a.next s))⟩)
    simp only [ENNReal.ofReal_toReal (hmf _)] at hr
    rw [ENNReal.toReal_add]
    · rw [← hd.2.1, ← hr.2.1]
    · apply ne_top_of_le_ne_top (by simp : (1 : ℝ≥0∞) ≠ ⊤)
      apply le_trans _ (detached_sum_le_one s hs.2)
      exact ENNReal.tsum_le_tsum fun a => by simpa using mul_le_mul_of_nonneg_left (hg' a.child) (show 0 ≤ detachedCoefficient s a from zero_le)
    · apply ne_top_of_le_ne_top (by simp : (1 : ℝ≥0∞) ≠ ⊤)
      apply le_trans _ (retained_sum_le_one s hs.2)
      exact ENNReal.tsum_le_tsum fun a => by simpa using mul_le_mul_of_nonneg_left (hm (a.next s)) (show 0 ≤ retainedCoefficient s a from zero_le)
  · exact ENNReal.toReal_ofReal (hg s).1

end CriticalFK.F14
