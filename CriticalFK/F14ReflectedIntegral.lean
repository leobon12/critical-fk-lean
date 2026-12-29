import CriticalFK.F14ReflectedPrimitive
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

namespace CriticalFK.F14
open Real Set Filter MeasureTheory
open scoped Topology

lemma reflectedLog_nonpos_below_one {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    reflectedLog t ≤ 0 := by
  rw [reflectedLog_eq (by linarith) (by linarith)]
  apply log_nonpos <;> nlinarith

lemma reflectedLog_nonpos_above_one {t : ℝ} (ht : 1 < t) (ht2 : t ≤ sqrt 2) :
    reflectedLog t ≤ 0 := by
  have hs := sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hsq : t ^ 2 ≤ 2 := by nlinarith [sqrt_nonneg (2 : ℝ)]
  rw [reflectedLog_eq (by linarith) (by linarith),
    show 1 - t ^ 2 = -(t ^ 2 - 1) by ring, log_neg_eq_log]
  apply log_nonpos <;> nlinarith

lemma reflectedLog_nonneg_far {t : ℝ} (ht : sqrt 2 ≤ t) : 0 ≤ reflectedLog t := by
  have hs := sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have ht1 : 1 < t := by nlinarith [sqrt_nonneg (2 : ℝ)]
  rw [reflectedLog_eq (by linarith) (by linarith),
    show 1 - t ^ 2 = -(t ^ 2 - 1) by ring, log_neg_eq_log]
  apply log_nonneg
  nlinarith [sqrt_nonneg (2 : ℝ)]

lemma reflectedLogPrimitive_continuousOn_nonneg :
    ContinuousOn reflectedLogPrimitive (Ici 0) := by
  intro t ht
  by_cases hz : t = 0
  · subst t
    apply continuousWithinAt_Ioi_iff_Ici.mp
    simpa [ContinuousWithinAt, reflectedLogPrimitive] using reflectedLogPrimitive_zero_limit
  · exact (reflectedLogPrimitive_continuousAt hz).continuousWithinAt

lemma reflectedLog_integrable_near :
    IntegrableOn (fun t : ℝ => reflectedLog t / t ^ 2) (Ioc 0 1) := by
  have h := intervalIntegral.integrableOn_deriv_of_nonneg
    (g := fun t => -reflectedLogPrimitive t)
    (g' := fun t => -(reflectedLog t / t ^ 2))
    (reflectedLogPrimitive_continuousOn_nonneg.neg.mono Icc_subset_Ici_self)
    (fun t ht => (reflectedLogPrimitive_hasDerivAt (by linarith [ht.1])
      (by linarith [ht.1]) (by linarith [ht.2])).neg)
    (fun t ht => neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg
      (reflectedLog_nonpos_below_one ht.1 ht.2) (sq_nonneg _)))
  simpa only [Pi.neg_def, neg_neg] using h.neg

lemma reflectedLog_integrable_middle :
    IntegrableOn (fun t : ℝ => reflectedLog t / t ^ 2) (Ioc 1 (sqrt 2)) := by
  have hcont : ContinuousOn reflectedLogPrimitive (Icc 1 (sqrt 2)) :=
    reflectedLogPrimitive_continuousOn_nonneg.mono (by intro t ht; exact le_trans zero_le_one ht.1)
  have h := intervalIntegral.integrableOn_deriv_of_nonneg hcont.neg
    (fun t ht => (reflectedLogPrimitive_hasDerivAt (by linarith [ht.1])
      (by linarith [ht.1]) (by linarith [ht.1])).neg)
    (fun t ht => neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg
      (reflectedLog_nonpos_above_one ht.1 ht.2.le) (sq_nonneg _)))
  simpa only [Pi.neg_def, neg_neg] using h.neg

lemma reflectedLog_integrable_far :
    IntegrableOn (fun t : ℝ => reflectedLog t / t ^ 2) (Ioi (sqrt 2)) := by
  have hs : 1 < sqrt (2 : ℝ) := by
    nlinarith [sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), sqrt_nonneg (2 : ℝ)]
  exact integrableOn_Ioi_deriv_of_nonneg
    ((reflectedLogPrimitive_continuousAt (by linarith : sqrt (2 : ℝ) ≠ 0)).continuousWithinAt)
    (fun t ht => reflectedLogPrimitive_hasDerivAt (by linarith [ht.out])
      (by linarith [ht.out]) (by linarith [ht.out]))
    (fun t ht => div_nonneg (reflectedLog_nonneg_far ht.le) (sq_nonneg _))
    reflectedLogPrimitive_atTop

lemma reflectedLog_integrable_above_one :
    IntegrableOn (fun t : ℝ => reflectedLog t / t ^ 2) (Ioi 1) := by
  have hs : 1 ≤ sqrt (2 : ℝ) := by
    nlinarith [sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), sqrt_nonneg (2 : ℝ)]
  convert reflectedLog_integrable_middle.union reflectedLog_integrable_far using 1
  ext t
  simp only [mem_union, mem_Ioc, mem_Ioi]
  constructor
  · intro ht
    rcases le_total t (sqrt 2) with h | h
    · exact Or.inl ⟨ht, h⟩
    · by_cases he : t = sqrt 2
      · exact Or.inl ⟨ht, he.le⟩
      · exact Or.inr (lt_of_le_of_ne h (Ne.symm he))
  · rintro (⟨ht, _⟩ | ht)
    · exact ht
    · exact lt_of_le_of_lt hs ht

lemma reflectedLog_integrable :
    IntegrableOn (fun t : ℝ => reflectedLog t / t ^ 2) (Ioi 0) := by
  convert reflectedLog_integrable_near.union reflectedLog_integrable_above_one using 1
  ext t
  simp only [mem_union, mem_Ioc, mem_Ioi]
  constructor
  · intro ht
    rcases le_or_gt t 1 with h | h
    · exact Or.inl ⟨ht, h⟩
    · exact Or.inr h
  · rintro (⟨ht, _⟩ | ht)
    · exact ht
    · linarith

lemma reflectedLog_integral_near :
    (∫ t in Ioc (0 : ℝ) 1, reflectedLog t / t ^ 2) = -2 * log 2 := by
  rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hi : IntervalIntegrable (fun t : ℝ => reflectedLog t / t ^ 2) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr reflectedLog_integrable_near
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (by norm_num : (0 : ℝ) < 1)
    (fun t ht => reflectedLogPrimitive_hasDerivAt (by linarith [ht.1])
      (by linarith [ht.1]) (by linarith [ht.2])) hi reflectedLogPrimitive_zero_limit
    ((reflectedLogPrimitive_continuousAt (by norm_num : (1 : ℝ) ≠ 0)).tendsto.mono_left
      nhdsWithin_le_nhds), sub_zero, reflectedLogPrimitive_one]

lemma reflectedLog_integral_above_one :
    (∫ t in Ioi (1 : ℝ), reflectedLog t / t ^ 2) = 2 * log 2 := by
  rw [integral_Ioi_of_hasDerivAt_of_tendsto
    ((reflectedLogPrimitive_continuousAt (by norm_num : (1 : ℝ) ≠ 0)).continuousWithinAt)
    (fun t ht => reflectedLogPrimitive_hasDerivAt (by linarith [ht.out])
      (by linarith [ht.out]) (by linarith [ht.out]))
    reflectedLog_integrable_above_one reflectedLogPrimitive_atTop, reflectedLogPrimitive_one]
  ring

/-- Cancellation of the reflected Cauchy logarithmic generator. -/
lemma reflectedLog_integral_zero :
    (∫ t in Ioi (0 : ℝ), reflectedLog t / t ^ 2) = 0 := by
  have hu : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := by
    ext t
    simp only [mem_union, mem_Ioc, mem_Ioi]
    constructor
    · intro ht
      rcases le_or_gt t 1 with h | h
      · exact Or.inl ⟨ht, h⟩
      · exact Or.inr h
    · rintro (⟨ht, _⟩ | ht)
      · exact ht
      · linarith
  rw [hu, setIntegral_union (by exact Set.disjoint_left.mpr (fun _ ht hs => not_lt_of_ge ht.2 hs))
    measurableSet_Ioi reflectedLog_integrable_near reflectedLog_integrable_above_one,
    reflectedLog_integral_near, reflectedLog_integral_above_one]
  ring

end CriticalFK.F14
