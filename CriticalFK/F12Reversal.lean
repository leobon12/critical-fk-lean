import CriticalFK.F12ReversalCoupling

/-! Total-variation convergence, including zero drift, from last-passage gluing. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology MoT
open scoped ENNReal NNReal
namespace CriticalFK.F12

theorem killingTime_le_bound {a K T : ℝ} (ha : 0 ≤ a) (hT : 0 ≤ T)
    {b : MoT.HalfPath} (hb : S01.killingTime a K b ≤ ENNReal.ofReal T) :
    K ≤ ‖horizon T b‖ + a * T := by
  have hh : ∃ t : ℝ≥0, downwardPath a K b t = 0 := by
    by_contra hn
    rw [killingTime_eq, if_neg hn] at hb
    exact ENNReal.ofReal_ne_top (top_unique hb)
  let τ := Lev.hitZero (downwardPath a K b)
  have ht : (τ : ℝ) ≤ T := by
    rw [killingTime_eq_hit hh] at hb
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
    simpa only [ENNReal.coe_toReal, ENNReal.toReal_ofReal hT] using h
  have hz : K + b τ - a * τ = 0 := by
    rw [← downwardPath_apply]
    exact QuantumZipper.Williams.hitLevel_mem (downwardPath a K b).continuous hh
  have hnorm := (horizon T b).norm_coe_le_norm ⟨(τ : ℝ), τ.coe_nonneg, ht⟩
  change ‖b (τ : ℝ).toNNReal‖ ≤ _ at hnorm
  rw [Real.toNNReal_coe, Real.norm_eq_abs] at hnorm
  have hl := (abs_le.1 hnorm).1
  have ham := mul_le_mul_of_nonneg_left ht ha
  linarith

theorem horizon_tail_tendsto (a T : ℝ) :
    Tendsto (fun K : ℝ => MoT.wiener {b | K ≤ ‖horizon T b‖ + a * T}) atTop (𝓝 0) := by
  have hm : Measurable (fun b : MoT.HalfPath => ‖horizon T b‖ + a * T) :=
    (continuous_horizon T).norm.measurable.add_const _
  have hi : (⋂ K : ℝ, {b : MoT.HalfPath | K ≤ ‖horizon T b‖ + a * T}) = ∅ := by
    apply eq_empty_iff_forall_notMem.2
    intro b hb
    have h := mem_iInter.1 hb (‖horizon T b‖ + a * T + 1)
    simp only [mem_setOf_eq] at h
    linarith
  have h := tendsto_measure_iInter_atTop (μ := MoT.wiener)
    (s := fun K : ℝ => {b | K ≤ ‖horizon T b‖ + a * T})
    (fun K => (measurableSet_le measurable_const hm).nullMeasurableSet)
    (fun K L hKL b hb => hKL.trans hb) ⟨0, measure_ne_top _ _⟩
  simpa only [hi, measure_empty, Function.comp_def] using h

theorem reversal_tendsto {a T : ℝ} (ha : 0 ≤ a) (hT : 0 < T) :
    Tendsto (fun K : ℝ => S01.variationDistance (S01.reversedLaw a K T)
      (S01.vectorWiener.map (S01.radialPath a T))) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (horizon_tail_tendsto a T)
    (Eventually.of_forall fun _ => bot_le)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with K hK
  apply (reversal_variation_bound ha hK T).trans
  have he : MoT.wiener (survives a K T)ᶜ =
      MoT.wiener {b | S01.killingTime a K b ≤ ENNReal.ofReal T} := by
    apply measure_congr
    filter_upwards [ae_finite_killingTime ha hK] with b hb
    simp [survives, hb, not_lt]
  rw [he]
  exact measure_mono fun b hb => killingTime_le_bound ha hT.le hb

theorem U2_2_Reversal_of : S01.U2_2_Reversal := by
  intro a ha T hT
  exact ⟨measurable_radialPath a T, fun K _ =>
    ⟨measurable_killingTime a K, measurable_reversedKilled a K T⟩, reversal_tendsto ha hT⟩

end CriticalFK.F12
