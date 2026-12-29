import CriticalFK.F10BarrierSuperharmonic
import CriticalFK.F10WeakRecords

/-! Uniform record estimates at shifted starting positions. -/
noncomputable section
open scoped ENNReal BigOperators
namespace CriticalFK.F10

theorem descending_record_bound_positive_center (lambda : ℝ) (hl : 0 < lambda)
    (hlh : lambda < 1 / 2) :
    ∃ C W : ℝ, 0 < C ∧ 1 ≤ W ∧ ∀ x w : ℝ, W ≤ w → 0 < x →
      recordMass x w ≤ ENNReal.ofReal (C * (w / x) ^ lambda) := by
  obtain ⟨C, W, hC, hW, hbound⟩ := descending_record_bound lambda hl hlh
  refine ⟨max C (4 ^ lambda), W, lt_of_lt_of_le hC (le_max_left _ _), hW, ?_⟩
  intro x w hw hx
  have hw0 : 0 < w := by linarith
  by_cases hfar : 4 * w ≤ x
  · exact (hbound x w hw hfar).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by positivity) _)))
  · apply (recordMass_le_one x w).trans
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    have hratio : 1 ≤ 4 * (w / x) := by rw [← mul_div_assoc, le_div_iff₀ hx]; linarith
    calc
      (1 : ℝ) = (1 : ℝ) ^ lambda := (Real.one_rpow _).symm
      _ ≤ (4 * (w / x)) ^ lambda := Real.rpow_le_rpow (by norm_num) hratio hl.le
      _ = 4 ^ lambda * (w / x) ^ lambda := Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by positivity) _)

theorem weakRecord_bound_shift {lambda C W : ℝ} (hl : 0 ≤ lambda) (hC : 0 ≤ C)
    (hbound : ∀ x w : ℝ, W ≤ w → 0 < x →
      recordMass x w ≤ ENNReal.ofReal (C * (w / x) ^ lambda))
    {x w d : ℝ} (hw : W ≤ w) (hw0 : 0 ≤ w) (hxw : w < x)
    (hd : 0 < d) (hdx : d / 2 ≤ x) (n : ℕ) :
    wordMass rawWeight n (fun v => weakRecordIn v x w) ≤
      ENNReal.ofReal ((C * 2 ^ lambda) * (w / d) ^ lambda) := by
  have hx : 0 < x := lt_of_le_of_lt hw0 hxw
  have he : wordMass rawWeight n (fun v => weakRecordIn v x w) =
      wordMass rawWeight n (fun v => recordIn v x w) := by
    unfold wordMass
    apply tsum_congr
    intro v
    dsimp only
    by_cases hv : recordIn v x w
    · have hh := recordIn_weak hv
      simp only [hv, hh, ite_true]
    · have hh : ¬weakRecordIn v x w := fun h => hv ((weakRecordIn_iff_recordIn v hxw).mp h)
      simp only [hv, hh, ite_false]
  rw [he]
  apply (le_iSup (fun n => wordMass rawWeight n (fun v => recordIn v x w)) n).trans
  apply (hbound x w hw hx).trans
  apply ENNReal.ofReal_le_ofReal
  rw [mul_assoc, ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (div_nonneg hw0 hd.le)]
  apply mul_le_mul_of_nonneg_left _ hC
  apply Real.rpow_le_rpow (div_nonneg hw0 hx.le) _ hl
  rw [← mul_div_assoc, div_le_div_iff₀ hx hd]
  nlinarith

end CriticalFK.F10
