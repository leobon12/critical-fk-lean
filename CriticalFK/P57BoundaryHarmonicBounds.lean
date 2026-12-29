import CriticalFK.P57BoundaryBrownianBounds

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P57.Boundary
open S31 (brownLaw brownGood brownRho brownQ brownQInf brownAlive diskRegular)
open S32

lemma phi_harmonic_bound (hM : S31.B0_Measurability) (hH : S31.B1_Harmonic)
    {b n T δ : ℝ} (hn : 0 < n) (hT : n ≤ T) (hδ : δ ∈ Icc (0 : ℝ) gapMax) (β : ℝ) :
    0 ≤ phi b n δ T β ∧ phi b n δ T β ≤
      Real.exp ((criticalExponent - δ) * β - (criticalExponent - δ) ^ 2 * n / 2) * weight δ (max 0 (b + criticalExponent * n - β)) := by
  have h := brownQ_harmonic_bound hM hH hn hT (gapRange_subset hδ) (R := b + criticalExponent * n - β)
  exact ⟨mul_nonneg (Real.exp_pos _).le h.1,
    mul_le_mul_of_nonneg_left h.2 (Real.exp_pos _).le⟩

lemma phi_start_bound (hM : S31.B0_Measurability) (hH : S31.B1_Harmonic)
    {b n T δ : ℝ} (hb : 0 ≤ b) (hn : 0 < n) (hT : n ≤ T)
    (hδ : δ ∈ Icc (0 : ℝ) gapMax) (β : ℝ) :
    phi b n δ T β ≤ 12 * Real.exp (criticalExponent * b) * Real.exp (n - barrier n / 2) := by
  by_cases hR : barrier n ≤ b + criticalExponent * n - β
  · have hr : 0 ≤ b + criticalExponent * n - β := (Real.rpow_nonneg hn.le _).trans hR
    have hh := (phi_harmonic_bound hM hH (b := b) hn hT hδ β).2
    rw [max_eq_right hr] at hh
    have he := endpoint_weight_bound hb hn.le hδ hr
    rw [show b + criticalExponent * n - (b + criticalExponent * n - β) = β by ring] at he
    exact hh.trans (he.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith)) (by positivity)))
  · simp only [phi, S32.Kernel.phi, brownQ_zero hT (lt_of_not_ge hR), mul_zero]
    positivity

lemma phiSH_harmonic_bound (hS : S31.B4_Survival) {b n T : ℝ}
    (hn : 0 < n) (hT : 2 * n ≤ T) (β : ℝ) :
    phiSH b n T β ≤ Real.sqrt (2 / Real.pi) *
      (Real.exp (criticalExponent * β - criticalExponent ^ 2 * n / 2) * S31.weight 0 (max 0 (b + criticalExponent * n - β))) := by
  by_cases hR : 0 < b + criticalExponent * n - β
  · have hh := mul_le_mul_of_nonneg_left (sh_survival_bound hS hn hT hR)
      (Real.exp_pos (criticalExponent * β - criticalExponent ^ 2 * n / 2)).le
    simpa only [phiSH, S32.Kernel.phiSH, S31.weight, ite_true, max_eq_right hR.le] using
      (show Real.exp (criticalExponent * β - criticalExponent ^ 2 * n / 2) * Real.sqrt T *
        (brownLaw (brownGood 0 n T (b + criticalExponent * n - β))).toReal ≤
        Real.sqrt (2 / Real.pi) * (Real.exp (criticalExponent * β - criticalExponent ^ 2 * n / 2) * (2 * (b + criticalExponent * n - β))) by
        nlinarith)
  · have hr := (le_of_not_gt hR).trans_lt (Real.rpow_pos_of_pos hn (1 / 8 : ℝ))
    rw [phiSH, S32.Kernel.phiSH, brownGood_null (by linarith) hr, ENNReal.toReal_zero, mul_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (Real.exp_pos _).le
      (weight_bounds (by norm_num) (le_max_left _ _)).1)

lemma phiSH_short_bound {b n T : ℝ} (β : ℝ) :
    phiSH b n T β ≤ Real.sqrt T * Real.exp (criticalExponent * β - criticalExponent ^ 2 * n / 2) := by
  have hp : (brownLaw (brownGood 0 n T (b + criticalExponent * n - β))).toReal ≤ 1 :=
    (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.one_ne_top).2 (prob_le_one)
  have hh := mul_le_mul_of_nonneg_left hp
    (show 0 ≤ Real.exp (criticalExponent * β - criticalExponent ^ 2 * n / 2) * Real.sqrt T by positivity)
  simpa only [mul_one, phiSH, S32.Kernel.phiSH, mul_comm (Real.sqrt T)] using hh

end CriticalFK.P57.Boundary
