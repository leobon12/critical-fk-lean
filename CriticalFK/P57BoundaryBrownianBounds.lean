import CriticalFK.P57BoundaryKernels

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P57.Boundary
open S31 (brownLaw brownGood brownRho brownQ brownQInf brownAlive diskRegular)
open S32

lemma phi_bounds (hQ : S31.B3_UniformTail) {b n T δ : ℝ}
    (hb : 0 ≤ b) (hn : 1 ≤ n) (hT : n ≤ T) (hδ : δ ∈ Icc (0 : ℝ) gapMax) (β : ℝ) :
    0 ≤ phi b n δ T β ∧ phi b n δ T β ≤ 12 * Real.exp (criticalExponent * b) * Real.exp (n) := by
  let R := b + criticalExponent * n - β
  by_cases hR : 0 ≤ R
  · have hq := hQ.1 n hn T hT δ (gapRange_subset hδ) R hR
    have he := endpoint_weight_bound hb (by linarith : 0 ≤ n) hδ hR
    have hw : Real.exp ((criticalExponent - δ) * β - (criticalExponent - δ) ^ 2 * n / 2) * (2 * R) ≤
        12 * Real.exp (criticalExponent * b) * Real.exp (n) := by
      have heR : 2 * R ≤ 12 * Real.exp (R / 6) := by linarith [Real.add_one_le_exp (R / 6)]
      have hid : b + criticalExponent * n - R = β := by dsimp [R]; ring
      have he0 := endpoint_exp_bound hb (by linarith : 0 ≤ n) hδ hR
      rw [hid] at he0
      calc
        _ ≤ Real.exp (criticalExponent * b + n - 2 * R / 3) * (12 * Real.exp (R / 6)) :=
          mul_le_mul he0 heR (by positivity) (Real.exp_pos _).le
        _ = 12 * Real.exp (criticalExponent * b) * Real.exp (n - R / 2) := by
          rw [mul_left_comm, ← Real.exp_add, mul_assoc, ← Real.exp_add]
          congr 2 <;> ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
    exact ⟨mul_nonneg (Real.exp_pos _).le hq.1,
      (mul_le_mul_of_nonneg_left hq.2 (Real.exp_pos _).le).trans hw⟩
  · have hr : R < barrier n := (lt_of_not_ge hR).trans_le (Real.rpow_nonneg (by linarith) _)
    dsimp [R] at hr
    simp only [phi, S32.Kernel.phi, brownQ_zero hT hr, mul_zero]
    exact ⟨le_rfl, by positivity⟩

lemma phiSH_bounds (hS : S31.B4_Survival) {b n T : ℝ}
    (hb : 0 ≤ b) (hn : 1 ≤ n) (hT : 2 * n ≤ T) (β : ℝ) :
    0 ≤ phiSH b n T β ∧ phiSH b n T β ≤
      (12 * Real.sqrt (2 / Real.pi)) * Real.exp (criticalExponent * b) * Real.exp (n) := by
  let R := b + criticalExponent * n - β
  have hnT : n ≤ T := by linarith
  refine ⟨by unfold phiSH S32.Kernel.phiSH; positivity, ?_⟩
  by_cases hR : 0 < R
  · have hsurv := sh_survival_bound hS (by linarith : 0 < n) hT hR
    have he := endpoint_weight_bound hb (by linarith : 0 ≤ n)
      (show (0 : ℝ) ∈ Icc 0 gapMax by constructor <;> positivity) hR.le
    have hid : b + criticalExponent * n - R = β := by dsimp [R]; ring
    rw [hid] at he
    simp only [S31.weight, if_pos rfl, sub_zero] at he
    have he' : Real.exp (criticalExponent * β - criticalExponent ^ 2 * n / 2) * (2 * R) ≤
        12 * Real.exp (criticalExponent * b) * Real.exp (n) := by
      exact he.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by linarith)) (by positivity))
    have hmul := mul_le_mul_of_nonneg_left hsurv (Real.exp_pos (criticalExponent * β - criticalExponent ^ 2 * n / 2)).le
    have hmul' := mul_le_mul_of_nonneg_left he' (Real.sqrt_nonneg (2 / Real.pi))
    dsimp [phiSH, S32.Kernel.phiSH]
    dsimp [R] at hmul hmul'
    nlinarith
  · have hr : R < barrier n := (le_of_not_gt hR).trans_lt (Real.rpow_pos_of_pos (by linarith) _)
    dsimp [R] at hr
    simp only [phiSH, S32.Kernel.phiSH, brownGood_null hnT hr, ENNReal.toReal_zero, mul_zero]
    positivity

end CriticalFK.P57.Boundary
