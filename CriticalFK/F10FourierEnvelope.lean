import CriticalFK.F10FourierDecay
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-! A single integrable envelope for the Fourier powers. -/
noncomputable section
open MeasureTheory Set
open scoped Topology
namespace CriticalFK.F10

instance latticeLaw_isProbability (p : PMF ℤ) : IsProbabilityMeasure (latticeLaw p) := by
  unfold latticeLaw
  exact (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).2 inferInstance

theorem raw_charFun_power_envelope {c δ ρ : ℝ} (hc : 0 < c)
    (hd : 0 < δ) (hd4 : δ ≤ 1 / 4) (hr : 0 ≤ ρ)
    (hsmall : ∀ t : ℝ, 0 < t → t ≤ δ →
      ‖charFun (latticeLaw rawPMF) t‖ ≤ Real.exp (-c * t * Real.log (1 / t)))
    (haway : ∀ t : ℝ, δ ≤ t → t ≤ Real.pi → ‖charFun (latticeLaw rawPMF) t‖ ≤ ρ)
    {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 ≤ t) (htpi : t ≤ Real.pi) :
    ‖charFun (latticeLaw rawPMF) t‖ ^ n ≤
      Real.exp (-(c / 2 * n * Real.log n) * t) +
        Real.exp (-(c * Real.log 4) * Real.sqrt n) + ρ ^ n := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hspos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hnpos
  have hssq := Real.sq_sqrt hnpos.le
  by_cases ht0 : t = 0
  · subst t
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_charFun_le_one (μ := latticeLaw rawPMF) 0) n
    simp only [one_pow] at h
    simp only [mul_zero, Real.exp_zero]
    linarith [Real.exp_pos (-(c * Real.log 4) * Real.sqrt n), pow_nonneg hr n]
  have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  by_cases htd : t ≤ δ
  · have hp := pow_le_pow_left₀ (norm_nonneg _) (hsmall t htpos htd) n
    rw [← Real.exp_nat_mul] at hp
    by_cases hts : t ≤ 1 / Real.sqrt n
    · have hlog : Real.log n / 2 ≤ Real.log (1 / t) := by
        rw [← Real.log_sqrt hnpos.le]
        apply Real.log_le_log hspos
        apply (le_div_iff₀ htpos).mpr
        have := (le_div_iff₀ hspos).mp hts
        nlinarith
      have he : Real.exp ((n : ℝ) * (-c * t * Real.log (1 / t))) ≤
          Real.exp (-(c / 2 * n * Real.log n) * t) := by
        apply Real.exp_le_exp.mpr
        have := mul_le_mul_of_nonneg_left hlog (show 0 ≤ (n : ℝ) * c * t by positivity)
        nlinarith
      exact (hp.trans he).trans (by linarith [Real.exp_pos (-(c * Real.log 4) * Real.sqrt n), pow_nonneg hr n])
    · have hlog : Real.log 4 ≤ Real.log (1 / t) := by
        apply Real.log_le_log (by norm_num)
        apply (le_div_iff₀ htpos).mpr
        linarith [htd.trans hd4]
      have hnt : Real.sqrt n ≤ (n : ℝ) * t := by
        have hs : 1 ≤ t * Real.sqrt n := (div_le_iff₀ hspos).mp (le_of_lt (lt_of_not_ge hts))
        have := mul_le_mul_of_nonneg_left hs hspos.le
        nlinarith
      have he : Real.exp ((n : ℝ) * (-c * t * Real.log (1 / t))) ≤
          Real.exp (-(c * Real.log 4) * Real.sqrt n) := by
        apply Real.exp_le_exp.mpr
        have h1 := mul_le_mul_of_nonneg_left hlog (show 0 ≤ (n : ℝ) * t by positivity)
        have h2 := mul_le_mul_of_nonneg_left hnt (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4))
        nlinarith
      exact (hp.trans he).trans (by linarith [Real.exp_pos (-(c / 2 * n * Real.log n) * t), pow_nonneg hr n])
  · have hp := pow_le_pow_left₀ (norm_nonneg _) (haway t (le_of_lt (lt_of_not_ge htd)) htpi) n
    exact hp.trans (by linarith [Real.exp_pos (-(c / 2 * n * Real.log n) * t), Real.exp_pos (-(c * Real.log 4) * Real.sqrt n)])

theorem integral_exponential_bound {A : ℝ} (hA : 0 < A) (b : ℝ) :
    (∫ t in 0..b, Real.exp (-A * t)) ≤ 1 / A := by
  have h := intervalIntegral.mul_integral_comp_mul_left (a := (0 : ℝ)) (b := b) (f := Real.exp) (-A)
  rw [mul_zero, integral_exp, Real.exp_zero] at h
  apply (le_div_iff₀ hA).mpr
  nlinarith [Real.exp_pos (-A * b)]

theorem raw_charFun_integral_even (n : ℕ) :
    (∫ t in (-Real.pi)..Real.pi, ‖charFun (latticeLaw rawPMF) t‖ ^ n) =
      2 * ∫ t in 0..Real.pi, ‖charFun (latticeLaw rawPMF) t‖ ^ n := by
  have hc : Continuous (fun t : ℝ => ‖charFun (latticeLaw rawPMF) t‖ ^ n) :=
    continuous_charFun.norm.pow n
  have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := Real.pi)
    (f := fun t : ℝ => ‖charFun (latticeLaw rawPMF) t‖ ^ n)
  simp only [charFun_neg, RCLike.norm_conj, neg_zero] at h
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (-Real.pi) 0) (hc.intervalIntegrable 0 Real.pi), ← h]
  ring

end CriticalFK.F10
