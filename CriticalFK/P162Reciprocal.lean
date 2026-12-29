import CriticalFK.P162Tails
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
open MeasureTheory Set Filter Real
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P162

lemma sub_le_sum_Ioc_inv_sq {k n : ℕ} (h : k ≤ n) :
    ((k : ℝ) + 1)⁻¹ - ((n : ℝ) + 1)⁻¹ ≤
      ∑ i ∈ Finset.Ioc k n, ((i : ℝ) ^ 2)⁻¹ := by
  refine Nat.le_induction ?_ ?_ n h
  · simp
  intro n hn ih
  rw [Finset.sum_Ioc_succ_top hn]
  calc
    _ ≤ ((k : ℝ) + 1)⁻¹ - ((n : ℝ) + 1)⁻¹ + (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
      have hn0 : 0 ≤ (n : ℝ) := n.cast_nonneg
      push_cast
      field_simp
      nlinarith
    _ ≤ _ := add_le_add ih le_rfl

lemma floor_scale_ratio {a : ℝ} (ha : 0 ≤ a) (c : ℝ) :
    Tendsto (fun P : ℝ => ((⌊a * P⌋₊ : ℝ) + c) / P) atTop (𝓝 a) := by
  have hf := tendsto_nat_floor_mul_div_atTop ha
  have hc : Tendsto (fun P : ℝ => c / P) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  simpa only [add_div, add_zero] using hf.add hc

lemma reciprocal_floor_limit {a : ℝ} (ha : 0 < a) (c : ℝ) :
    Tendsto (fun P : ℝ => P * ((⌊a * P⌋₊ : ℝ) + c)⁻¹)
      atTop (𝓝 a⁻¹) := by
  simpa only [inv_div, ← div_eq_mul_inv] using (floor_scale_ratio ha.le c).inv₀ ha.ne'

lemma reciprocal_lattice_limit {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Tendsto (fun P : ℝ => P *
      ∑ i ∈ Finset.Ioc ⌊a * P⌋₊ ⌊b * P⌋₊, ((i : ℝ) ^ 2)⁻¹)
      atTop (𝓝 (a⁻¹ - b⁻¹)) := by
  have hb := ha.trans hab
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    ((reciprocal_floor_limit ha 1).sub (reciprocal_floor_limit hb 1))
    ((reciprocal_floor_limit ha 0).sub (reciprocal_floor_limit hb 0))
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with P hP
    have habP : ⌊a * P⌋₊ ≤ ⌊b * P⌋₊ := Nat.floor_mono (by nlinarith)
    simpa only [mul_sub] using mul_le_mul_of_nonneg_left
      (sub_le_sum_Ioc_inv_sq habP) hP.le
  · have hf : Tendsto (fun P : ℝ => ⌊a * P⌋₊) atTop atTop :=
      tendsto_nat_floor_atTop.comp (tendsto_id.const_mul_atTop ha)
    filter_upwards [eventually_gt_atTop (0 : ℝ), hf.eventually (eventually_gt_atTop 0)] with P hP hfP
    have habP : ⌊a * P⌋₊ ≤ ⌊b * P⌋₊ := Nat.floor_mono (by nlinarith)
    simpa only [add_zero, mul_sub] using mul_le_mul_of_nonneg_left
      (sum_Ioc_inv_sq_le_sub (α := ℝ) (by omega) habP) hP.le

lemma log_mul_ratio {a : ℝ} (ha : 0 < a) :
    Tendsto (fun P : ℝ => log (a * P) / log P) atTop (𝓝 1) := by
  have hc : Tendsto (fun P : ℝ => log a / log P) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_log_atTop
  have hh := hc.add_const 1
  simp only [zero_add] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with P hP
  rw [log_mul ha.ne' (ne_of_gt (zero_lt_one.trans hP))]
  field_simp [(log_pos hP).ne']

end CriticalFK.P162
