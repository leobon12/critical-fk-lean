import CriticalFK.P384Count
import CriticalFK.F14SpineKilling
import CriticalFK.S19DefsTree

/-! P384: the word masses, mean volumes and the spine kernel of S19 are those of
the recursive codes of F14. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology Classical
namespace CriticalFK.P384
open F14 S19

theorem marked_eq (a : Step) : S08.markedWeight a = markedRawWeight a := by
  cases a <;> simp only [S08.markedWeight, markedRawWeight, f_eq, critC]

theorem stopped_eq {p : ℕ} (hp : 0 < p) (t s : ℕ) (w : Word) :
    stoppedAtom p t s w = if IsSegmentFrom p t s w then
      ENNReal.ofReal (transformedWeight markedRawWeight criticalF s w) else 0 := by
  induction t generalizing s w with
  | zero =>
    by_cases hw : w = []
    · subst hw; simp [stoppedAtom, IsSegmentFrom, transformedWeight]
    · simp [stoppedAtom, IsSegmentFrom, hw]
  | succ t ih =>
    have hband : (s = 0 ∨ ¬ InBand p s) ↔ ¬ InBand p s :=
      ⟨fun h => h.elim (fun h0 hb => by have := hb.1; omega) id, Or.inr⟩
    by_cases hs : InBand p s
    · have hs0 : 0 < s := by have := hs.1; omega
      cases w with
      | nil => simp [stoppedAtom, hs, hs0.ne', IsSegmentFrom]
      | cons a w =>
        have h1 : stoppedAtom p (t + 1) s (a :: w) =
            stepAtom s a * stoppedAtom p t (a.next s) w := by
          rw [stoppedAtom, ite_eq_right (by rw [hband]; exact fun h => h hs)]
        rw [h1, ih, stepAtom]
        by_cases hv : a.Valid s
        swap
        · simp [hv, IsSegmentFrom]
        by_cases hw : IsSegmentFrom p t (a.next s) w
        swap
        · simp [hw, IsSegmentFrom]
        have hall : IsSegmentFrom p (t + 1) s (a :: w) := ⟨hs, hv, hw⟩
        have hr : 0 ≤ criticalF (a.next s) / criticalF s :=
          div_nonneg (criticalF_pos partition_finite _).le (criticalF_pos partition_finite _).le
        rw [ite_eq_left ⟨hs0, hv⟩, ite_eq_left hw, ite_eq_left hall, transformedWeight,
          ENNReal.ofReal_mul (mul_nonneg (markedRawWeight_nonneg a) hr),
          ENNReal.ofReal_mul (markedRawWeight_nonneg a), rawAtom, marked_eq, f_eq, f_eq, mul_assoc]
    · cases w with
      | nil => simp [stoppedAtom, hs, IsSegmentFrom, transformedWeight]
      | cons a w => simp [stoppedAtom, hs, IsSegmentFrom]

/-- The law of the stopped word in S19 is the law read from a random code. -/
theorem word_eq (p : ℕ) (hp : p > 0) (w : Word) : wordMass p w = segmentWordMass p w := by
  rw [wordMass, stopped_eq hp]
  split_ifs with hw
  · rw [segmentWordMass_real p hp w hw, realWordPartition_likelihood partition_finite p w
      (segment_valid ⟨hp, segmentBudget_pos p, hw⟩)]
  · rw [segmentWordMass_invalid p hp w hw]

theorem mean_eq (p : ℕ) : meanVolume p = diskMeanVolume p := by
  have h := weight_test p (fun N => (N : ℝ≥0∞))
  rw [meanVolume, S03.criticalDisk, lintegral_critical, h, partition_eq, diskMeanVolume,
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun d => ?_
  rw [diskMass, div_eq_mul_inv]
  ring

theorem children_eq {p : ℕ} (hp : 0 < p) (q : ℕ) : meanChildren p q = expectedChildCount p q := by
  simp only [meanChildren, word_eq p hp]
  rw [word_expectation p (fun w => (((children p w).count q : ℕ) : ℝ≥0∞)), expectedChildCount]
  refine tsum_congr fun d => ?_
  by_cases hd : diskMass p d = 0
  · simp [hd]
  obtain ⟨hw, hper⟩ := diskMass_ne_zero hd
  have hc := run_segment_children p (segmentBudget p) d hw
  rw [hper] at hc
  congr 2
  rw [← hc, childCount, List.count, List.countP_map, List.countP_eq_length_filter]
  congr 2

theorem exposed_word (w : Word) : exposedVolume w = wordExposure w := by
  unfold exposedVolume wordExposure
  congr 1

theorem exposed_eq {p : ℕ} (hp : 0 < p) : expectedExposed p = exposedMeanVolume p := by
  simp only [expectedExposed, word_eq p hp, exposed_word]
  rw [word_expectation p (fun w => ((wordExposure w : ℕ) : ℝ≥0∞)), exposedMeanVolume]
  exact tsum_congr fun d => by rw [segment_exposure]

theorem K_eq (p q : ℕ) : K p q = spineKernel p q := by
  unfold K spineKernel
  by_cases hp : 0 < p
  · rw [children_eq hp, mean_eq, mean_eq]
  · simp [hp]

end CriticalFK.P384
