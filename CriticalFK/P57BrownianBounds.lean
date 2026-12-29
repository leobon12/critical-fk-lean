import CriticalFK.P57Kernels

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P57
open S31

lemma brownGood_start {δ a T R : ℝ} (haT : a ≤ T) (w : MoT.HalfPath)
    (h0 : w 0 = 0) (hg : w ∈ brownGood δ a T R) : barrier a ≤ R := by
  have hh := hg a ⟨le_rfl, haT⟩
  simpa [brownRho, h0] using hh

lemma brownGood_null {δ a T R : ℝ} (haT : a ≤ T) (hR : R < barrier a) :
    brownLaw (brownGood δ a T R) = 0 := by
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [MoT.S04L1.ae_wiener_zero] with w hw
  exact fun hg => (not_le_of_gt hR) (brownGood_start haT w hw hg)

lemma brownQ_zero {δ a T R : ℝ} (haT : a ≤ T) (hR : R < barrier a) :
    brownQ δ a T R = 0 := by
  unfold brownQ
  rw [Measure.restrict_eq_zero.mpr (brownGood_null haT hR), integral_zero_measure]

lemma brownGood_subset_alive {a T : ℝ} (ha : 0 < a) (haT : a ≤ T) (δ R : ℝ) :
    brownGood δ a T R ⊆ brownAlive δ 0 (T - a) R := by
  intro w hw s hs
  have hsa : a + s ∈ Icc a T := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hb : 0 < barrier (a + s) := Real.rpow_pos_of_pos (by linarith [hs.1]) _
  have he : brownRho δ a R w (a + s) = brownRho δ 0 R w s := by
    simp [brownRho]
  exact hb.trans_le (he ▸ hw (a + s) hsa)

lemma sh_survival_bound (hS : S31.B4_Survival) {a T R : ℝ}
    (ha : 0 < a) (hT : 2 * a ≤ T) (hR : 0 < R) :
    Real.sqrt T * (brownLaw (brownGood 0 a T R)).toReal ≤
      2 * Real.sqrt (2 / Real.pi) * R := by
  have haT : a ≤ T := by linarith
  have ht : 0 ≤ T - a := sub_nonneg.mpr haT
  have hp : (brownLaw (brownGood 0 a T R)).toReal ≤
      (brownLaw (brownAlive 0 0 (T - a) R)).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono (brownGood_subset_alive ha haT 0 R))
  have hroot : Real.sqrt T ≤ 2 * Real.sqrt (T - a) := by
    have he := Real.sqrt_le_sqrt (show T ≤ 4 * (T - a) by linarith)
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)] at he
    norm_num at he ⊢
    exact he
  calc
    _ ≤ (2 * Real.sqrt (T - a)) * (brownLaw (brownAlive 0 0 (T - a) R)).toReal :=
      mul_le_mul hroot hp (ENNReal.toReal_nonneg) (by positivity)
    _ ≤ _ := by
      have hh := hS.1 (T - a) ht R hR
      nlinarith

lemma phi_bounds (hQ : S31.B3_UniformTail) {b n T δ : ℝ}
    (hb : 0 ≤ b) (hn : 1 ≤ n) (hT : n ≤ T) (hδ : δ ∈ Icc (0 : ℝ) 1) (β : ℝ) :
    0 ≤ phi b n δ T β ∧ phi b n δ T β ≤ 4 * Real.exp (2 * b) * Real.exp (2 * n) := by
  let R := b + 2 * n - β
  by_cases hR : 0 ≤ R
  · have hq := hQ.1 n hn T hT δ hδ R hR
    have he := endpoint_weight_bound hb (by linarith : 0 ≤ n) hδ hR
    have hw : Real.exp ((2 - δ) * β - (2 - δ) ^ 2 * n / 2) * (2 * R) ≤
        4 * Real.exp (2 * b) * Real.exp (2 * n) := by
      have heR : 2 * R ≤ 4 * Real.exp (R / 2) := by linarith [Real.add_one_le_exp (R / 2)]
      have hid : b + 2 * n - R = β := by dsimp [R]; ring
      have he0 := endpoint_exp_bound hb (by linarith : 0 ≤ n) hδ hR
      rw [hid] at he0
      calc
        _ ≤ Real.exp (2 * b + 2 * n - R) * (4 * Real.exp (R / 2)) :=
          mul_le_mul he0 heR (by positivity) (Real.exp_pos _).le
        _ = 4 * Real.exp (2 * b) * Real.exp (2 * n - R / 2) := by
          rw [mul_left_comm, ← Real.exp_add, mul_assoc, ← Real.exp_add]
          congr 2 <;> ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
    exact ⟨mul_nonneg (Real.exp_pos _).le hq.1,
      (mul_le_mul_of_nonneg_left hq.2 (Real.exp_pos _).le).trans hw⟩
  · have hr : R < barrier n := (lt_of_not_ge hR).trans_le (Real.rpow_nonneg (by linarith) _)
    dsimp [R] at hr
    simp only [phi, brownQ_zero hT hr, mul_zero]
    exact ⟨le_rfl, by positivity⟩

lemma phiSH_bounds (hS : S31.B4_Survival) {b n T : ℝ}
    (hb : 0 ≤ b) (hn : 1 ≤ n) (hT : 2 * n ≤ T) (β : ℝ) :
    0 ≤ phiSH b n T β ∧ phiSH b n T β ≤
      (4 * Real.sqrt (2 / Real.pi)) * Real.exp (2 * b) * Real.exp (2 * n) := by
  let R := b + 2 * n - β
  have hnT : n ≤ T := by linarith
  refine ⟨by unfold phiSH; positivity, ?_⟩
  by_cases hR : 0 < R
  · have hsurv := sh_survival_bound hS (by linarith : 0 < n) hT hR
    have he := endpoint_weight_bound hb (by linarith : 0 ≤ n)
      (show (0 : ℝ) ∈ Icc 0 1 by norm_num) hR.le
    have hid : b + 2 * n - R = β := by dsimp [R]; ring
    rw [hid] at he
    simp only [S31.weight, if_pos rfl, sub_zero] at he
    have he' : Real.exp (2 * β - 2 * n) * (2 * R) ≤
        4 * Real.exp (2 * b) * Real.exp (2 * n) := by
      have he0 : (2 : ℝ) ^ 2 * n / 2 = 2 * n := by ring
      rw [he0] at he
      exact he.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by linarith)) (by positivity))
    have hmul := mul_le_mul_of_nonneg_left hsurv (Real.exp_pos (2 * β - 2 * n)).le
    have hmul' := mul_le_mul_of_nonneg_left he' (Real.sqrt_nonneg (2 / Real.pi))
    dsimp [phiSH]
    dsimp [R] at hmul hmul'
    nlinarith
  · have hr : R < barrier n := (le_of_not_gt hR).trans_lt (Real.rpow_pos_of_pos (by linarith) _)
    dsimp [R] at hr
    simp only [phiSH, brownGood_null hnT hr, ENNReal.toReal_zero, mul_zero]
    positivity

end CriticalFK.P57
