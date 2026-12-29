import CriticalFK.P57BrownianBounds

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P57
open S31

lemma brownQ_harmonic_bound (hM : S31.B0_Measurability) (hH : S31.B1_Harmonic)
    {a T δ R : ℝ} (ha : 0 < a) (hT : a ≤ T) (hδ : δ ∈ Icc (0 : ℝ) 1) :
    0 ≤ brownQ δ a T R ∧ brownQ δ a T R ≤ weight δ (max 0 R) := by
  obtain ⟨ma, mg, _, hi, _⟩ := hM δ hδ a ha.le T hT R
  have hsub : brownGood δ a T R ⊆ brownAlive δ a T R := by
    intro w hw s hs
    exact (Real.rpow_pos_of_pos (ha.trans_le hs.1) _).trans_le (hw s hs)
  have hn : ∀ w ∈ brownAlive δ a T R, 0 ≤ weight δ (brownRho δ a R w T) := by
    intro w hw
    exact (weight_bounds hδ.1 (hw T ⟨hT, le_rfl⟩).le).1
  have hnn : 0 ≤ brownQ δ a T R := by
    rw [brownQ, ← integral_indicator mg]
    apply integral_nonneg
    intro w
    change (0 : ℝ) ≤ (brownGood δ a T R).indicator (fun w => S31.weight δ (brownRho δ a R w T)) w
    by_cases hw : w ∈ brownGood δ a T R
    · simpa only [indicator_of_mem hw] using hn w (hsub hw)
    · simp only [indicator_of_notMem hw, le_refl]
  refine ⟨hnn, ?_⟩
  by_cases hR : 0 < R
  · rw [max_eq_right hR.le, ← hH δ hδ a ha.le T hT R hR]
    rw [brownQ, ← integral_indicator mg, ← integral_indicator ma]
    apply integral_mono (hi.indicator mg) (hi.indicator ma)
    intro w
    by_cases hw : w ∈ brownGood δ a T R
    · simp only [indicator_of_mem hw, indicator_of_mem (hsub hw), le_refl]
    · rw [indicator_of_notMem hw]
      by_cases hw' : w ∈ brownAlive δ a T R
      · simpa only [indicator_of_mem hw'] using hn w hw'
      · simp only [indicator_of_notMem hw', le_refl]
  · have hr : R < barrier a := (le_of_not_gt hR).trans_lt (Real.rpow_pos_of_pos ha _)
    rw [brownQ_zero hT hr]
    exact (weight_bounds hδ.1 (le_max_left _ _)).1

lemma phi_harmonic_bound (hM : S31.B0_Measurability) (hH : S31.B1_Harmonic)
    {b n T δ : ℝ} (hn : 0 < n) (hT : n ≤ T) (hδ : δ ∈ Icc (0 : ℝ) 1) (β : ℝ) :
    0 ≤ phi b n δ T β ∧ phi b n δ T β ≤
      Real.exp ((2 - δ) * β - (2 - δ) ^ 2 * n / 2) * weight δ (max 0 (b + 2 * n - β)) := by
  have h := brownQ_harmonic_bound hM hH hn hT hδ (R := b + 2 * n - β)
  exact ⟨mul_nonneg (Real.exp_pos _).le h.1,
    mul_le_mul_of_nonneg_left h.2 (Real.exp_pos _).le⟩

lemma phi_start_bound (hM : S31.B0_Measurability) (hH : S31.B1_Harmonic)
    {b n T δ : ℝ} (hb : 0 ≤ b) (hn : 0 < n) (hT : n ≤ T)
    (hδ : δ ∈ Icc (0 : ℝ) 1) (β : ℝ) :
    phi b n δ T β ≤ 4 * Real.exp (2 * b) * Real.exp (2 * n - barrier n / 2) := by
  by_cases hR : barrier n ≤ b + 2 * n - β
  · have hr : 0 ≤ b + 2 * n - β := (Real.rpow_nonneg hn.le _).trans hR
    have hh := (phi_harmonic_bound hM hH (b := b) hn hT hδ β).2
    rw [max_eq_right hr] at hh
    have he := endpoint_weight_bound hb hn.le hδ hr
    rw [show b + 2 * n - (b + 2 * n - β) = β by ring] at he
    exact hh.trans (he.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith)) (by positivity)))
  · simp only [phi, brownQ_zero hT (lt_of_not_ge hR), mul_zero]
    positivity

lemma phiSH_harmonic_bound (hS : S31.B4_Survival) {b n T : ℝ}
    (hn : 0 < n) (hT : 2 * n ≤ T) (β : ℝ) :
    phiSH b n T β ≤ Real.sqrt (2 / Real.pi) *
      (Real.exp (2 * β - 2 * n) * S31.weight 0 (max 0 (b + 2 * n - β))) := by
  by_cases hR : 0 < b + 2 * n - β
  · have hh := mul_le_mul_of_nonneg_left (sh_survival_bound hS hn hT hR)
      (Real.exp_pos (2 * β - 2 * n)).le
    simpa only [phiSH, S31.weight, ite_true, max_eq_right hR.le] using
      (show Real.exp (2 * β - 2 * n) * Real.sqrt T *
        (brownLaw (brownGood 0 n T (b + 2 * n - β))).toReal ≤
        Real.sqrt (2 / Real.pi) * (Real.exp (2 * β - 2 * n) * (2 * (b + 2 * n - β))) by
        nlinarith)
  · have hr := (le_of_not_gt hR).trans_lt (Real.rpow_pos_of_pos hn (1 / 8 : ℝ))
    rw [phiSH, brownGood_null (by linarith) hr, ENNReal.toReal_zero, mul_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (Real.exp_pos _).le
      (weight_bounds (by norm_num) (le_max_left _ _)).1)

lemma phiSH_short_bound {b n T : ℝ} (β : ℝ) :
    phiSH b n T β ≤ Real.sqrt T * Real.exp (2 * β - 2 * n) := by
  have hp : (brownLaw (brownGood 0 n T (b + 2 * n - β))).toReal ≤ 1 :=
    (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.one_ne_top).2 (prob_le_one)
  have hh := mul_le_mul_of_nonneg_left hp
    (show 0 ≤ Real.exp (2 * β - 2 * n) * Real.sqrt T by positivity)
  simpa only [mul_one, phiSH, mul_comm (Real.sqrt T)] using hh

end CriticalFK.P57
