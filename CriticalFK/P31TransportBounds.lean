import CriticalFK.P31Transport

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P31

lemma transportSize_abs_le (r : Index) (skew : Bool) (x : ℝ) :
    |transportSize r skew x| ≤ 1 + |x| := by
  have hw := positiveWeight_pos skew r
  have hr : 0 < (r : ℝ) := lt_of_lt_of_le zero_lt_one r.property.1
  have hq : 0 ≤ 1 / (r : ℝ) := by positivity
  have hq1 : 1 / (r : ℝ) ≤ 1 := (div_le_one hr).mpr r.property.1
  have hpow : ∀ a : ℝ, 0 ≤ a → a ≤ |x| → a ^ (1 / (r : ℝ)) ≤ 1 + |x| := by
    intro a ha hax
    by_cases ha1 : a ≤ 1
    · exact (Real.rpow_le_one ha ha1 hq).trans (by linarith [abs_nonneg x])
    · exact (Real.rpow_le_self_of_one_le (le_of_not_ge ha1) hq1).trans (by linarith)
  by_cases hx : 0 < x
  · rw [transportSize, if_pos hx, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    apply hpow _ (by positivity)
    rw [abs_of_pos hx]
    apply (div_le_self (mul_nonneg (positiveWeight_pos skew r).le hx.le) r.property.1).trans
    exact mul_le_of_le_one_left hx.le (positiveWeight_le_one skew r)
  · have hx' : 0 ≤ -x := neg_nonneg.mpr (le_of_not_gt hx)
    rw [transportSize, if_neg hx, abs_neg,
      abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    apply hpow _ (by positivity)
    rw [abs_of_nonpos (le_of_not_gt hx)]
    exact div_le_self (by linarith) r.property.1

lemma transportSize_small (r : Index) (skew : Bool) {δ x : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hx : |x| ≤ δ ^ 2) :
    |transportSize r skew x| ≤ δ := by
  have hw := positiveWeight_pos skew r
  have hr : 0 < (r : ℝ) := lt_of_lt_of_le zero_lt_one r.property.1
  have hr2 : (r : ℝ) ≤ 2 := r.property.2.trans (by norm_num)
  have hd : δ ^ 2 ≤ δ ^ (r : ℝ) := by
    simpa only [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_ge hδ hδ1 hr2
  have hp : ∀ a : ℝ, 0 ≤ a → a ≤ |x| → a ^ (1 / (r : ℝ)) ≤ δ := by
    intro a ha hax
    have h := Real.rpow_le_rpow ha (hax.trans (hx.trans hd)) (show 0 ≤ 1 / (r : ℝ) by positivity)
    rw [← Real.rpow_mul hδ.le, mul_one_div_cancel hr.ne', Real.rpow_one] at h
    exact h
  by_cases hx0 : 0 < x
  · rw [transportSize, if_pos hx0, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    apply hp _ (by positivity)
    rw [abs_of_pos hx0]
    apply (div_le_self (mul_nonneg (positiveWeight_pos skew r).le hx0.le) r.property.1).trans
    exact mul_le_of_le_one_left hx0.le (positiveWeight_le_one skew r)
  · have hx' : 0 ≤ -x := neg_nonneg.mpr (le_of_not_gt hx0)
    rw [transportSize, if_neg hx0, abs_neg,
      abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    apply hp _ (by positivity)
    rw [abs_of_nonpos (le_of_not_gt hx0)]
    exact div_le_self (by linarith) r.property.1

def tailMark (δ : ℝ) : ℝ → ℝ := {x : ℝ | δ < |x|}.indicator id

lemma measurable_tailMark (δ : ℝ) : Measurable (tailMark δ) :=
  measurable_id.indicator (measurableSet_lt measurable_const measurable_abs)

lemma tailMark_abs_le (δ x : ℝ) : |tailMark δ x| ≤ |x| := by
  unfold tailMark
  by_cases hx : x ∈ {x : ℝ | δ < |x|}
  · rw [indicator_of_mem hx]
    rfl
  · rw [indicator_of_notMem hx, abs_zero]
    exact abs_nonneg _

lemma tailMark_transport_zero (r : Index) (skew : Bool) {δ x : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hx : |x| ≤ δ ^ 2) :
    tailMark δ (transportSize r skew x) = 0 := by
  exact indicator_of_notMem (show transportSize r skew x ∉ {x : ℝ | δ < |x|} from
    not_lt.mpr (transportSize_small r skew hδ hδ1 hx)) _

lemma tailMark_limit (skew : Bool) (r : ℕ → Index)
    (hr : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 1)) {δ x : ℝ} (hx : |x| ≠ δ) :
    Tendsto (fun n => tailMark δ (transportSize (r n) skew x)) atTop (𝓝 (tailMark δ x)) := by
  have h := transportSize_limit_sequence skew r hr x
  by_cases hδ : δ < |x|
  · have he := h.abs.eventually (lt_mem_nhds hδ)
    have hx' : x ∈ {x : ℝ | δ < |x|} := hδ
    rw [tailMark, indicator_of_mem hx']
    apply h.congr'
    filter_upwards [he] with n hn
    exact (indicator_of_mem (show transportSize (r n) skew x ∈ {x : ℝ | δ < |x|} from hn) id).symm
  · have hδ' : |x| < δ := lt_of_le_of_ne (le_of_not_gt hδ) hx
    have he := h.abs.eventually (gt_mem_nhds hδ')
    have hx' : x ∉ {x : ℝ | δ < |x|} := hδ
    rw [tailMark, indicator_of_notMem hx']
    apply tendsto_const_nhds.congr'
    filter_upwards [he] with n hn
    exact (indicator_of_notMem (show transportSize (r n) skew x ∉ {x : ℝ | δ < |x|} from
      not_lt.mpr hn.le) id).symm

end CriticalFK.P31
