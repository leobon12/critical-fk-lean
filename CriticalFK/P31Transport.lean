import CriticalFK.P31Intensity

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P31

lemma positiveWeight_pos (skew : Bool) (r : Index) : 0 < positiveWeight skew r := by
  cases skew with
  | false => exact zero_lt_one
  | true =>
    change 0 < -Real.cos (Real.pi * (r : ℝ))
    have hπ := Real.pi_pos
    have hr1 := r.property.1
    have hr2 := r.property.2
    apply neg_pos.mpr
    apply Real.cos_neg_of_pi_div_two_lt_of_lt <;> nlinarith

lemma positiveWeight_le_one (skew : Bool) (r : ℝ) : positiveWeight skew r ≤ 1 := by
  cases skew with
  | false => exact le_rfl
  | true => exact neg_le.mpr (Real.neg_one_le_cos _)

@[simp] lemma transportSize_critical (skew : Bool) (x : ℝ) :
    transportSize 1 skew x = x := by
  simp [transportSize]

lemma measurable_transportSize (r : ℝ) (skew : Bool) :
    Measurable (transportSize r skew) := by
  apply Measurable.ite measurableSet_Ioi <;> fun_prop

lemma measurable_transportAtoms (r : ℝ) (skew : Bool) :
    Measurable (transportAtoms r skew) := by
  apply Measure.measurable_map
  exact measurable_fst.prodMk ((measurable_transportSize r skew).comp measurable_snd)

lemma transportSize_pos (r : Index) (skew : Bool) {x : ℝ} (hx : 0 < x) :
    0 < transportSize r skew x := by
  rw [transportSize, if_pos hx]
  exact Real.rpow_pos_of_pos (div_pos (mul_pos (positiveWeight_pos skew r) hx)
    (lt_of_lt_of_le zero_lt_one r.property.1)) _

lemma transportSize_neg (r : Index) (skew : Bool) {x : ℝ} (hx : x < 0) :
    transportSize r skew x < 0 := by
  rw [transportSize, if_neg (not_lt.mpr hx.le)]
  exact neg_neg_of_pos (Real.rpow_pos_of_pos (div_pos (neg_pos.mpr hx)
    (lt_of_lt_of_le zero_lt_one r.property.1)) _)

lemma continuousAt_transportSize_index (skew : Bool) (x : ℝ) :
    ContinuousAt (fun r : ℝ => transportSize r skew x) 1 := by
  have hi : ContinuousAt (fun r : ℝ => 1 / r) 1 :=
    continuousAt_const.div continuousAt_id one_ne_zero
  by_cases hx : 0 < x
  · simp only [transportSize, if_pos hx]
    exact (((continuous_positiveWeight skew).continuousAt.mul continuousAt_const).div
      continuousAt_id one_ne_zero).rpow hi (Or.inr (by norm_num))
  · simp only [transportSize, if_neg hx]
    exact ((continuousAt_const.div continuousAt_id one_ne_zero).rpow hi
      (Or.inr (by norm_num))).neg

lemma transportSize_limit (skew : Bool) (x : ℝ) :
    Tendsto (fun r : ℝ => transportSize r skew x) (𝓝 1) (𝓝 x) := by
  simpa using (continuousAt_transportSize_index skew x).tendsto

lemma transportSize_limit_sequence (skew : Bool) (r : ℕ → Index)
    (hr : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 1)) (x : ℝ) :
    Tendsto (fun n => transportSize (r n) skew x) atTop (𝓝 x) :=
  (transportSize_limit skew x).comp hr

end CriticalFK.P31
