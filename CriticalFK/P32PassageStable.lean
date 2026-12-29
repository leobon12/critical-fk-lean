import CriticalFK.P32PassageIncrements

/-! Brownian strict first passage is a half-stable subordinator. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace CriticalFK.P32.Passage

open MoT.Lev MoT.Pf.S22_G5a

lemma time_zero_ae : ∀ᵐ w : C(ℝ≥0, ℝ) ∂wiener, Time w 0 = 0 :=
  ae_negative_near_zero.mono fun _ h => zero_time h

lemma time_laplace (a : ℝ≥0) {q : ℝ} (hq : 0 ≤ q) :
    ∫ w : C(ℝ≥0, ℝ), Real.exp (-q * (Time w a : ℝ)) ∂wiener =
      Real.exp (-(Real.sqrt 2 * a * q ^ (1 / 2 : ℝ))) := by
  rcases hq.eq_or_lt with rfl | hq
  · simp [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)]
  rcases eq_or_lt_of_le (zero_le : 0 ≤ a) with ha | ha
  · subst a
    have he : (fun w : C(ℝ≥0, ℝ) => Real.exp (-q * (Time w 0 : ℝ))) =ᵐ[wiener]
        fun _ => (1 : ℝ) := by
      filter_upwards [time_zero_ae] with w hw
      simp [hw]
    rw [integral_congr_ae he]
    simp
  · have he : (fun w : C(ℝ≥0, ℝ) => Real.exp (-q * (Time w a : ℝ))) =ᵐ[wiener]
        fun w => Real.exp (-q * (Hit a w : ℝ)) := by
      filter_upwards [hit_eq_time_ae a] with w hw
      rw [hw]
    rw [integral_congr_ae he, laplace_hit_pos (NNReal.coe_pos.2 ha) hq,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    simp only [Real.sqrt_eq_rpow]
    congr 2
    ring

theorem first_passage_stable :
    IsStableSub (1 / 2) (Real.sqrt 2)
      (fun a (w : C(ℝ≥0, ℝ)) => (Time w a : ℝ)) wiener where
  meas := time_measurable
  zero := time_zero_ae.mono fun _ h => by simp [h]
  indep := time_independent_increments
  stat _ _ h := time_stationary h
  cadlag := ae_unbounded_below.mono fun _ h => cadlag_time fun a => h (-(a : ℝ))
  mono := ae_unbounded_below.mono fun _ h a b hab =>
    NNReal.coe_le_coe.2 (monotone_time (fun a => h (-(a : ℝ))) hab)
  laplace a _ hq := time_laplace a hq

lemma ae_range_subset_records :
    ∀ᵐ w : C(ℝ≥0, ℝ) ∂wiener, closure (range (Time w)) ⊆ recordTimes w := by
  filter_upwards [ae_zero, ae_unbounded_below] with w h0 h
  exact range_subset_records w.continuous h0 fun a => h (-(a : ℝ))

#print axioms first_passage_stable
#print axioms ae_range_subset_records

end CriticalFK.P32.Passage
