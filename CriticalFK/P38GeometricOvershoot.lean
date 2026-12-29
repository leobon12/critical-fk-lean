import CriticalFK.P38RenewalBound
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic

/-! Summing one-step jump estimates over multiplicative scale intervals.
The resulting overshoot estimate does not depend on the initial value. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical ENNReal

namespace CriticalFK.P38

def radiusScale (L q : ℝ) (j : ℕ) : ℝ := L * (q⁻¹) ^ j

theorem radiusScale_pos {L q : ℝ} (hL : 0 < L) (hq : 0 < q) (j : ℕ) :
    0 < radiusScale L q j := mul_pos hL (pow_pos (inv_pos.2 hq) j)

theorem radiusScale_ge {L q : ℝ} (hL : 0 ≤ L) (hq0 : 0 < q) (hq1 : q < 1)
    (j : ℕ) : L ≤ radiusScale L q j := by
  exact le_mul_of_one_le_right hL
    (one_le_pow₀ (le_of_lt (one_lt_inv₀ hq0 |>.2 hq1)))

theorem radiusScale_step {L q : ℝ} (hq : q ≠ 0) (j : ℕ) :
    q * radiusScale L q (j + 1) = radiusScale L q j := by
  simp only [radiusScale, pow_succ]
  field_simp

theorem exists_radiusScale {L q x : ℝ} (hL : 0 < L) (hq0 : 0 < q) (hq1 : q < 1)
    (hx : L ≤ x) : ∃ j, radiusScale L q j ≤ x ∧ x < radiusScale L q (j + 1) := by
  obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near ((one_le_div hL).2 hx)
    ((one_lt_inv₀ hq0).2 hq1)
  refine ⟨j, ?_, ?_⟩
  · have he := (le_div_iff₀ hL).1 hj
    simpa only [radiusScale, mul_comm] using he
  · have he := (div_lt_iff₀ hL).1 hj'
    simpa only [radiusScale, mul_comm] using he

theorem geometric_overshoot_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ℕ → Ω → ℝ} {L q t : ℝ}
    (hL : 0 < L) (hq0 : 0 < q) (hq1 : q < 1)
    {w : ℕ → ℝ≥0∞} {C : ℝ≥0∞}
    (hocc : ∀ j, (∑' n, μ {ω | radiusScale L q j ≤ X n ω ∧
      X n ω < radiusScale L q (j + 1)}) ≤ C)
    (hjump : ∀ j n, μ {ω | radiusScale L q j ≤ X n ω ∧
      X n ω < radiusScale L q (j + 1) ∧ X (n + 1) ω < t} ≤
      w j * μ {ω | radiusScale L q j ≤ X n ω ∧ X n ω < radiusScale L q (j + 1)}) :
    μ {ω | ∃ n, L ≤ X n ω ∧ X (n + 1) ω < t} ≤ (∑' j, w j) * C := by
  apply overshoot_union_bound (V := fun j n => {ω | radiusScale L q j ≤ X n ω ∧
    X n ω < radiusScale L q (j + 1)})
    (J := fun j n => {ω | radiusScale L q j ≤ X n ω ∧
      X n ω < radiusScale L q (j + 1) ∧ X (n + 1) ω < t}) ?_ hjump hocc
  rintro ω ⟨n, hn, ht⟩
  obtain ⟨j, hj, hj'⟩ := exists_radiusScale hL hq0 hq1 hn
  exact mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨n, hj, hj', ht⟩⟩

theorem radiusScale_ratio {L q : ℝ} (hL : L ≠ 0) (hq : q ≠ 0) (t : ℝ) (j : ℕ) :
    t / radiusScale L q j = (t / L) * q ^ j := by
  simp only [radiusScale, inv_pow]
  field_simp

theorem tsum_radius_power {L q t C α : ℝ} (hL : 0 < L) (hq : 0 < q)
    (ht : 0 ≤ t) (hC : 0 ≤ C) :
    (∑' j, ENNReal.ofReal (C * (t / radiusScale L q j) ^ α)) =
      ENNReal.ofReal (C * (t / L) ^ α) * (1 - ENNReal.ofReal (q ^ α))⁻¹ := by
  have he (j : ℕ) : ENNReal.ofReal (C * (t / radiusScale L q j) ^ α) =
      ENNReal.ofReal (C * (t / L) ^ α) * (ENNReal.ofReal (q ^ α)) ^ j := by
    rw [radiusScale_ratio hL.ne' hq.ne',
      Real.mul_rpow (div_nonneg ht hL.le) (pow_nonneg hq.le j),
      ← Real.rpow_pow_comm hq.le, ← mul_assoc,
      ENNReal.ofReal_mul (mul_nonneg hC (Real.rpow_nonneg (div_nonneg ht hL.le) α)),
      ENNReal.ofReal_pow (Real.rpow_nonneg hq.le α)]
  simp_rw [he]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]

theorem radius_power_sum_tendsto {q t C α : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ht : 0 ≤ t) (hC : 0 ≤ C) (hα : 0 < α) {p : ℝ≥0∞} (hp : p ≠ 0) :
    Tendsto (fun L : ℝ =>
      (∑' j, ENNReal.ofReal (C * (t / radiusScale L q j) ^ α)) * p⁻¹)
      atTop (𝓝 0) := by
  have hquot : Tendsto (fun L : ℝ => t / L) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using tendsto_inv_atTop_zero.const_mul t
  have hpow : Tendsto (fun L : ℝ => (t / L) ^ α) atTop (𝓝 0) := by
    simpa only [Real.zero_rpow hα.ne', Function.comp_def] using
      ((Real.continuous_rpow_const hα.le).tendsto 0).comp hquot
  have hbase : Tendsto (fun L : ℝ => ENNReal.ofReal (C * (t / L) ^ α)) atTop (𝓝 0) := by
    simpa only [mul_zero, ENNReal.ofReal_zero, Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hpow.const_mul C)
  have hr : ENNReal.ofReal (q ^ α) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 (Real.rpow_lt_one hq0.le hq1 hα)
  have hf : (1 - ENNReal.ofReal (q ^ α))⁻¹ ≠ ∞ :=
    ENNReal.inv_ne_top.2 (ne_of_gt (tsub_pos_iff_lt.2 hr))
  have hlim := ENNReal.Tendsto.mul_const
    (ENNReal.Tendsto.mul_const hbase (Or.inr hf)) (Or.inr (ENNReal.inv_ne_top.2 hp))
  simp only [zero_mul] at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  rw [tsum_radius_power hL hq0 ht hC]

#print axioms geometric_overshoot_bound

end CriticalFK.P38
