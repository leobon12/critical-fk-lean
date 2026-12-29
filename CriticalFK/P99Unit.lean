import CriticalFK.P99Raw
import CriticalFK.P99Gamma
import CriticalFK.P90Units

/-! P99, U4.2-unit-limit: the units `b_γ` converge, and the critical area has the inverse exponential law. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal Classical

namespace CriticalFK.P99
open CriticalFK.S04

/-- Area over squared perimeter. -/
def ratio (γ : ℝ) (ω : StripNoise) : ℝ := (shapeArea γ ω).toReal / (shapePerimeter γ ω).toReal ^ 2

theorem shape_mem {γ : ℝ} (h : Subcritical γ) : shape γ ∈ Icc (1 : ℝ) 2 := by
  have hγ := sub_mem h
  have h1 : 8 / 3 < γ ^ 2 := (Real.sqrt_lt' hγ.1).1 h.1
  have h2 : γ ^ 2 < 4 := by nlinarith [hγ.1, hγ.2]
  unfold shape
  exact ⟨by rw [le_div_iff₀ (by linarith)]; linarith, by rw [div_le_iff₀ (by linarith)]; linarith⟩

theorem tendsto_shape : Tendsto shape (𝓝[<] (2:ℝ)) (𝓝 1) := by
  have h : ContinuousAt shape 2 := by
    unfold shape
    exact continuousAt_const.div (continuousAt_id.pow 2) (by norm_num)
  have h2 : shape 2 = 1 := by norm_num [shape]
  exact h2 ▸ h.tendsto.mono_left nhdsWithin_le_nhds

theorem perimeter_eq {γ : ℝ} (h : Subcritical γ) : shapePerimeter γ = initialPerimeter γ := by
  funext ω
  rw [shapePerimeter, stripLengthInitial, ite_eq_right h.2.ne]; rfl

theorem measurable_ratio (h : U4_2_untilted_limit) {γ : ℝ} (hγ : Subcritical γ ∨ γ = 2) : Measurable (ratio γ) := by
  have h1 := (Measure.measurable_coe MeasurableSet.univ).comp (h.2.1 γ hγ).2.1
  exact (measurable_shapeArea γ).ennreal_toReal.div (h1.ennreal_toReal.pow_const 2)

theorem area_ratio {γ : ℝ} (hγ : 0 < γ) {ℓ : ℝ} (hℓ : 0 < ℓ) {ω : StripNoise}
    (hV : 0 < shapePerimeter γ ω ∧ shapePerimeter γ ω < ⊤) :
    (S04.stripArea γ (shift (stripShape γ ω) (perimeterShift γ ℓ (shapePerimeter γ ω))) univ).toReal =
      ℓ ^ 2 * ratio γ ω := by
  rw [stripArea_shift, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, exp_area hγ hℓ hV,
    ENNReal.toReal_ofReal (by positivity), ratio, shapeArea]
  ring

/-- The law of the ratio below criticality. -/
theorem law_ratio (h : U4_2_untilted_limit) {γ : ℝ} (hγ : Subcritical γ) :
    (diskTilt γ).map (ratio γ) = diskAreaLaw (shape γ) (boundaryScaleBelow γ) := by
  have hm := sub_mem hγ
  have hS := (P90.scale_spec hγ).2 1 one_pos
  rw [mul_one, initialAreaLaw, ← P90.disk_eq hm, initialDiskLaw] at hS
  have hA : Measurable fun h : StripField => (stripAreaBelow γ h univ).toReal :=
    ((Measure.measurable_coe MeasurableSet.univ).comp (P47.measurable_normalizedChaos γ _)).ennreal_toReal
  rw [Measure.map_map hA (P90.measurable_field γ 1)] at hS
  rw [← hS]
  refine Measure.map_congr ((P90.tilt_ac γ).ae_le ?_)
  filter_upwards [(h.2.1 γ (Or.inl hγ)).2.2] with ω hω
  have := area_ratio hm.1 one_pos hω.2.2
  rw [one_pow, one_mul] at this
  rw [← this, perimeter_eq hγ, S04.stripArea, ite_eq_right hγ.2.ne]
  rfl

theorem integral_ratio (h : U4_2_untilted_limit) {γ : ℝ} (hγ : Subcritical γ) {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ ω, g (ratio γ ω) ∂diskTilt γ = ∫ e, g (boundaryScaleBelow γ ^ 2 / e) ∂gammaMeasure (shape γ) 1 := by
  have h1 : ∫ ω, g (ratio γ ω) ∂diskTilt γ = ∫ x, g x ∂(diskTilt γ).map (ratio γ) :=
    (integral_map (measurable_ratio h (Or.inl hγ)).aemeasurable hg.aestronglyMeasurable).symm
  have hd : Measurable fun e : ℝ => boundaryScaleBelow γ ^ 2 / e := measurable_const.div measurable_id
  rw [h1, law_ratio h hγ, P90.areaLaw_gamma _ (P90.scale_spec hγ).1]
  exact integral_map hd.aemeasurable hg.aestronglyMeasurable

/-- Bounded functions of the ratio have converging means. -/
theorem ratio_limit (h : U4_2_untilted_limit) (h' : U4_2_vanishing_tilt) {g : ℝ → ℝ} (hg : Continuous g) {C : ℝ}
    (hC : ∀ x, |g x| ≤ C) :
    Tendsto (fun γ => ∫ ω, g (ratio γ ω) ∂diskTilt γ) (𝓝[<] (2:ℝ)) (𝓝 (∫ ω, g (ratio 2 ω) ∂stripNoiseLaw)) := by
  refine tendsto_of_sequences fun u hu hs => ?_
  obtain ⟨ms, hms, H⟩ := subsequence h hu hs
  refine ⟨ms, tilt_limit (tilt_of_vanishing h') (hu.comp hms.tendsto_atTop) (fun n => hs _)
    (F := fun n ω => g (ratio (u (ms n)) ω))
    (fun n => (hg.measurable.comp (measurable_ratio h (Or.inl (hs _)))).aestronglyMeasurable) (fun n ω => hC _) ?_⟩
  filter_upwards [H, (h.2.1 2 (Or.inr rfl)).2.2] with ω H hω
  have hV : (shapePerimeter 2 ω).toReal ^ 2 ≠ 0 := pow_ne_zero 2 (ENNReal.toReal_pos hω.2.2.1.ne' hω.2.2.2.ne).ne'
  exact (hg.tendsto _).comp (H.2.1.div (H.2.2.pow 2) hV)

theorem glue_mean (h : U4_2_untilted_limit) :
    0 < ∫ ω, expNegInvGlue (ratio 2 ω) ∂stripNoiseLaw ∧ ∫ ω, expNegInvGlue (ratio 2 ω) ∂stripNoiseLaw < 1 := by
  have hm : Measurable fun ω => expNegInvGlue (ratio 2 ω) :=
    continuous_glue.measurable.comp (measurable_ratio h (Or.inr rfl))
  have hi : Integrable (fun ω => expNegInvGlue (ratio 2 ω)) stripNoiseLaw :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (expNegInvGlue.nonneg _)]; exact expNegInvGlue_le_one _)
  have key : ∀ f : StripNoise → ℝ, Integrable f stripNoiseLaw → (∀ᵐ ω ∂stripNoiseLaw, 0 < f ω) →
      0 < ∫ ω, f ω ∂stripNoiseLaw := fun f hf hp => by
    rw [integral_pos_iff_support_of_nonneg_ae (hp.mono fun ω h => h.le) hf]
    have e : Function.support f =ᵐ[stripNoiseLaw] univ :=
      eventuallyEqSet_univ.2 (hp.mono fun ω h => h.ne')
    rw [measure_congr e, measure_univ]; exact one_pos
  refine ⟨key _ hi ?_, ?_⟩
  · filter_upwards [(h.2.1 2 (Or.inr rfl)).2.2] with ω hω
    exact expNegInvGlue.pos_of_pos (div_pos (ENNReal.toReal_pos hω.1.ne' hω.2.1.ne)
      (pow_pos (ENNReal.toReal_pos hω.2.2.1.ne' hω.2.2.2.ne) 2))
  · have := key (fun ω => 1 - expNegInvGlue (ratio 2 ω)) ((integrable_const 1).sub hi)
      (ae_of_all _ fun ω => sub_pos.2 (expNegInvGlue_lt_one _))
    rw [integral_sub (integrable_const 1) hi, integral_const, probReal_univ, one_smul] at this
    linarith

/-- The units converge to a positive number. -/
theorem scale_tendsto (h : U4_2_untilted_limit) (h' : U4_2_vanishing_tilt) :
    ∃ b, 0 < b ∧ Tendsto boundaryScaleBelow (𝓝[<] (2:ℝ)) (𝓝 b) := by
  have hr : ∀ᶠ γ in 𝓝[<] (2:ℝ), 0 < shape γ := sub_near.mono fun γ hγ => zero_lt_one.trans_le (shape_mem hγ).1
  have hb : ∀ᶠ γ in 𝓝[<] (2:ℝ), 0 < boundaryScaleBelow γ := sub_near.mono fun γ hγ => (P90.scale_spec hγ).1
  have hm := glue_mean h
  refine ⟨_, scale_limit hr tendsto_shape hb hm.1 hm.2 ?_⟩
  refine (ratio_limit h h' continuous_glue (C := 1) fun x => by
    rw [abs_of_nonneg (expNegInvGlue.nonneg _)]; exact expNegInvGlue_le_one _).congr' ?_
  filter_upwards [sub_near] with γ hγ
  rw [integral_ratio h hγ continuous_glue,
    laplace_gamma (zero_lt_one.trans_le (shape_mem hγ).1) (P90.scale_spec hγ).1]

theorem scale_critical (h : U4_2_untilted_limit) (h' : U4_2_vanishing_tilt) :
    0 < boundaryScaleCritical ∧ Tendsto boundaryScaleBelow (𝓝[<] (2:ℝ)) (𝓝 boundaryScaleCritical) := by
  obtain ⟨b, hb, H⟩ := scale_tendsto h h'
  rw [show boundaryScaleCritical = b from H.limUnder_eq]
  exact ⟨hb, H⟩

/-- The law of the ratio at criticality. -/
theorem law_critical (h : U4_2_untilted_limit) (h' : U4_2_vanishing_tilt) :
    stripNoiseLaw.map (ratio 2) = diskAreaLaw 1 boundaryScaleCritical := by
  obtain ⟨hb, H⟩ := scale_critical h h'
  have hR := measurable_ratio h (Or.inr rfl)
  have : IsProbabilityMeasure (stripNoiseLaw.map (ratio 2)) :=
    (Measure.isProbabilityMeasure_map_iff hR.aemeasurable).2 inferInstance
  have := P90.areaLaw_probability one_pos hb
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
  have hd : Measurable fun e : ℝ => boundaryScaleCritical ^ 2 / e := measurable_const.div measurable_id
  rw [integral_map hR.aemeasurable g.continuous.aestronglyMeasurable, P90.areaLaw_gamma _ hb,
    integral_map hd.aemeasurable g.continuous.aestronglyMeasurable]
  obtain ⟨v, hv⟩ := exists_seq_tendsto (𝓝[<] (2:ℝ))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hv.eventually sub_near)
  have hu : Tendsto (fun n => v (n + N)) atTop (𝓝[<] (2:ℝ)) := hv.comp (tendsto_add_atTop_nat N)
  have hs : ∀ n, Subcritical (v (n + N)) := fun n => hN _ (Nat.le_add_left _ _)
  have hC : ∀ x, |g x| ≤ ‖g‖ := fun x => g.norm_coe_le_norm x
  refine tendsto_nhds_unique ((ratio_limit h h' g.continuous hC).comp hu) ?_
  refine (tendsto_gamma (fun n => shape_mem (hs n)) (tendsto_shape.comp hu) (H.comp hu) g.continuous hC).congr fun n => ?_
  exact (integral_ratio h (hs n) g.continuous).symm

theorem scale_two : boundaryScale 2 = boundaryScaleCritical := by simp [boundaryScale]

theorem measurable_smul_measure (b : ℝ) : Measurable fun μ : FiniteMeasure ℂ => b.toNNReal • μ := by
  refine Measurable.subtype_mk ?_
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  show Measurable fun μ : FiniteMeasure ℂ => ((b.toNNReal • μ : FiniteMeasure ℂ) : Measure ℂ) A
  simp only [FiniteMeasure.toMeasure_smul, Measure.smul_apply]
  exact ((Measure.measurable_coe hA).comp measurable_subtype_coe).const_smul _

/-- The states at a fixed perimeter are measurable. -/
theorem measurable_diskState (h' : U4_2_vanishing_tilt) {γ : ℝ} (hγ : Subcritical γ ∨ γ = 2)
    (hb : 0 < boundaryScale γ) {s : ℝ} (hs : 0 < s) :
    Measurable (fun ω => diskState γ (diskField γ s ω)) := by
  have h1 := (h'.2.2.2 (s / boundaryScale γ) (div_pos hs hb)).1 γ hγ
  have h2 := h1.fst.prodMk (h1.snd.fst.prodMk ((measurable_smul_measure (boundaryScale γ)).comp h1.snd.snd))
  have e : (fun ω => diskState γ (diskField γ s ω)) = fun ω => _ := funext fun ω => diskState_eq hb _
  rw [e]
  exact h2

/-- **U4.2-unit-limit.** -/
theorem U4_2_unit_limit_of (h2 : CriticalFK.S04.U4_2_untilted_limit) (h3 : CriticalFK.S04.U4_2_vanishing_tilt) :
    CriticalFK.S04.U4_2_unit_limit := by
  obtain ⟨hb, H⟩ := scale_critical h2 h3
  refine ⟨hb, H, fun b h => tendsto_nhds_unique h H, law_critical h2 h3, fun s hs => ⟨?_, P90.areaLaw_gamma 1 hs⟩⟩
  have hb2 : 0 < boundaryScale 2 := scale_two ▸ hb
  have hD := measurable_diskState h3 (Or.inr rfl) hb2 hs
  have hf : Measurable fun d : DiskState => (d.2.1 : Measure ℂ).real univ :=
    ((Measure.measurable_coe MeasurableSet.univ).comp
      (measurable_subtype_coe.comp measurable_snd.fst)).ennreal_toReal
  have hR := measurable_ratio h2 (Or.inr rfl)
  rw [S04.criticalDisk, diskLaw, shapeLaw, ite_eq_left rfl, Measure.map_map hf hD]
  have hc : 0 < s / boundaryScaleCritical := div_pos hs hb
  have e := P90.areaLaw_scale 1 hb hc
  rw [div_mul_cancel₀ _ hb.ne', ← law_critical h2 h3, Measure.map_map (measurable_const_mul _) hR] at e
  rw [← e]
  refine Measure.map_congr ?_
  filter_upwards [(h2.2.1 2 (Or.inr rfl)).2.2] with ω hω
  have hA : S04.stripArea 2 (diskField 2 s ω) univ < ⊤ := by
    rw [S04.diskField, stripArea_shift, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hω.2.1
  show ((diskState 2 (diskField 2 s ω)).2.1 : Measure ℂ).real univ = _
  rw [diskState_eq hb2]
  show (areaOf 2 (diskField 2 s ω) : Measure ℂ).real univ = _
  rw [coe_areaOf hA, Measure.real, Measure.map_apply measurable_compactify MeasurableSet.univ, preimage_univ, S04.diskField,
    scale_two, area_ratio two_pos hc hω.2.2]
  rfl

end CriticalFK.P99
