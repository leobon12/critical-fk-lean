import CriticalFK.P414Inverse

/-! P418: the bounded inverse fact of E11.23, p.212. No hypotheses. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal
namespace CriticalFK.P418

theorem prob_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → Y} (hf : AEMeasurable f μ) : IsProbabilityMeasure (μ.map f) :=
  (Measure.isProbabilityMeasure_map_iff hf).mpr inferInstance

theorem response_continuous (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Continuous (S22.calibrationResponse μ) := by
  unfold S22.calibrationResponse
  refine continuous_of_dominated (bound := fun _ => 1) (fun a => (P414.integrable_tanh μ a).1)
    (fun a => ae_of_all _ fun y => P414.abs_tanh_le _) (integrable_const _)
    (ae_of_all _ fun y => P414.tanh_continuous.comp (continuous_id.mul continuous_const))

theorem response_zero (μ : Measure ℝ) : S22.calibrationResponse μ 0 = 0 := by
  simp [S22.calibrationResponse]

theorem response_strictMonoOn (μ : Measure ℝ) [IsFiniteMeasure μ] (h : ∀ᵐ y ∂μ, 0 ≤ y)
    (hp : 0 < μ (Ioi 0)) : StrictMonoOn (S22.calibrationResponse μ) (Ici 0) := by
  intro a _ b _ hab
  have hle : ∀ᵐ y ∂μ, 0 ≤ Real.tanh (b * y) - Real.tanh (a * y) := h.mono fun y hy =>
    sub_nonneg.mpr (P414.tanh_strictMono.monotone (mul_le_mul_of_nonneg_right hab.le hy))
  unfold S22.calibrationResponse
  rw [← sub_pos, ← integral_sub (P414.integrable_tanh μ b) (P414.integrable_tanh μ a),
    integral_pos_iff_support_of_nonneg_ae hle
      ((P414.integrable_tanh μ b).sub (P414.integrable_tanh μ a))]
  refine hp.trans_le (measure_mono fun y hy => ?_)
  exact (sub_pos.mpr (P414.tanh_strictMono (mul_lt_mul_of_pos_right hab hy))).ne'

theorem tanh_tendsto : Tendsto Real.tanh atTop (𝓝 1) := by
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun a ha =>
    Eventually.of_forall fun x => (Real.tanh_lt_one x).trans ha⟩
  have hm : max a 0 ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [le_max_right a 0], max_lt ha one_pos⟩
  filter_upwards [eventually_gt_atTop (Real.artanh (max a 0))] with x hx
  refine (le_max_left a 0).trans_lt ?_
  rw [← Real.tanh_artanh hm]
  exact P414.tanh_strictMono hx

theorem response_tendsto (μ : Measure ℝ) [IsFiniteMeasure μ] (h : ∀ᵐ y ∂μ, 0 ≤ y) :
    Tendsto (S22.calibrationResponse μ) atTop (𝓝 (μ (Ioi 0)).toReal) := by
  have he : (μ (Ioi 0)).toReal = ∫ y, (Ioi (0 : ℝ)).indicator (fun _ => (1 : ℝ)) y ∂μ := by
    rw [integral_indicator measurableSet_Ioi]; simp [Measure.real]
  rw [he]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (Eventually.of_forall fun a => (P414.integrable_tanh μ a).1)
    (Eventually.of_forall fun a => ae_of_all _ fun y => P414.abs_tanh_le _) (integrable_const _) ?_
  filter_upwards [h] with y hy
  rcases hy.eq_or_lt with rfl | hy
  · simp
  · rw [indicator_of_mem (mem_Ioi.mpr hy)]
    exact tanh_tendsto.comp (tendsto_id.atTop_mul_const hy)

theorem root_exists_unique (μ : Measure ℝ) [IsProbabilityMeasure μ] (h : ∀ᵐ y ∂μ, 0 ≤ y)
    {t : ℝ} (ht : 0 < t) (hp : ENNReal.ofReal t < μ (Ioi 0)) :
    ∃! a : ℝ, 0 < a ∧ S22.calibrationResponse μ a = t := by
  have hmono := response_strictMonoOn μ h (zero_le.trans_lt hp)
  have hlt : t < (μ (Ioi 0)).toReal := by
    rwa [← ENNReal.ofReal_lt_iff_lt_toReal ht.le (measure_ne_top _ _)]
  obtain ⟨b, hb, hb0⟩ := (((tendsto_order.mp (response_tendsto μ h)).1 t hlt).and
    (eventually_ge_atTop 0)).exists
  obtain ⟨a, ha, hat⟩ := intermediate_value_Icc hb0 (response_continuous μ).continuousOn
    (show t ∈ Icc _ _ from ⟨(response_zero μ).trans_le ht.le, hb.le⟩)
  have ha0 : 0 < a := by
    refine lt_of_le_of_ne ha.1 fun h0 => ?_
    rw [← h0, response_zero] at hat
    exact ht.ne hat
  exact ⟨a, ⟨ha0, hat⟩, fun c hc => hmono.injOn hc.1.le ha0.le (hc.2.trans hat.symm)⟩

theorem root_spec {μ : Measure ℝ} {t : ℝ}
    (h : ∃! a : ℝ, 0 < a ∧ S22.calibrationResponse μ a = t) :
    0 < S22.calibrationRoot μ t ∧ S22.calibrationResponse μ (S22.calibrationRoot μ t) = t := by
  unfold S22.calibrationRoot
  rw [dite_eq_left h]
  exact Classical.choose_spec h.exists

theorem CalibrationInverse_of : CriticalFK.S22.CalibrationInverse := by
  intro μ _ h t ht hp
  have hr := root_exists_unique μ h ht hp
  exact ⟨response_continuous μ, response_strictMonoOn μ h (zero_le.trans_lt hp), response_zero μ,
    response_tendsto μ h, hr, root_spec hr⟩

#print axioms CalibrationInverse_of
end CriticalFK.P418
