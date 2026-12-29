import CriticalFK.P968Stable

/-! Stable limits on events which settle, and coordinates which converge at almost every sample. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical unitInterval BoundedContinuousFunction
namespace CriticalFK.P968

variable {Z : Type} [MeasurableSpace Z] {P : Measure Z} [IsProbabilityMeasure P]
variable {E : Type} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]

/-- Stable convergence restricted to events which settle at almost every sample. -/
theorem StableTo.on_events {X : ℕ → Z → E} {L : Z × I → E} (h : StableTo P X L)
    (hX : ∀ j, Measurable (X j)) {S : ℕ → Set Z} {T A : Set Z}
    (hS : ∀ j, NullMeasurableSet (S j) P) (hT : NullMeasurableSet T P)
    (hA : NullMeasurableSet A P)
    (hs : ∀ᵐ z ∂P, ∀ᶠ j in atTop, (z ∈ S j ↔ z ∈ T)) (f : E →ᵇ ℝ) :
    Tendsto (fun j => ∫ z in S j ∩ A, f (X j z) ∂P) atTop
      (𝓝 (∫ w in Prod.fst ⁻¹' (T ∩ A), f (L w) ∂(P.prod (volume : Measure I)))) := by
  have hTA : Integrable ((T ∩ A).indicator fun _ => (1:ℝ)) P :=
    (integrable_const _).indicator₀ (hT.inter hA)
  have h1 := h _ f hTA
  have hq := (Measure.quasiMeasurePreserving_fst (μ := P) (ν := (volume : Measure I)))
  have e1 : ∫ w, (T ∩ A).indicator (fun _ => (1:ℝ)) w.1 * f (L w) ∂(P.prod (volume : Measure I)) =
      ∫ w in Prod.fst ⁻¹' (T ∩ A), f (L w) ∂(P.prod (volume : Measure I)) := by
    rw [← integral_indicator₀ ((hT.inter hA).preimage hq)]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    by_cases hw : w.1 ∈ T ∩ A
    · simp only [indicator, mem_preimage, ite_eq_left hw, one_mul]
    · simp only [indicator, mem_preimage, ite_eq_right hw, zero_mul]
  rw [e1] at h1
  have hfm (j) : Measurable fun z => f (X j z) := f.continuous.measurable.comp (hX j)
  have h2 : Tendsto (fun j => ∫ z, (S j ∩ A).indicator (fun z => f (X j z)) z -
      (T ∩ A).indicator (fun _ => (1:ℝ)) z * f (X j z) ∂P) atTop (𝓝 (∫ _, (0:ℝ) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 2 * ‖f‖) (fun j => ?_)
      (integrable_const _) (fun j => Eventually.of_forall fun z => ?_) ?_
    · exact ((hfm j).aestronglyMeasurable.indicator₀ ((hS j).inter hA)).sub
        (hTA.aestronglyMeasurable.mul (hfm j).aestronglyMeasurable)
    · have hb := f.norm_coe_le_norm (X j z)
      have hb0 := norm_nonneg f
      by_cases hz : z ∈ S j ∩ A <;> by_cases hz' : z ∈ T ∩ A <;>
        simp only [indicator, hz, hz', ite_true, ite_false, one_mul, zero_mul, sub_self, sub_zero,
          zero_sub, norm_neg, norm_zero] <;> linarith
    · filter_upwards [hs] with z hz
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hz] with j hj
      by_cases hz' : z ∈ T <;> by_cases ha : z ∈ A <;> simp [indicator, hj, hz', ha]
  have h3 := h2.add h1
  simp only [integral_zero, zero_add] at h3
  refine h3.congr fun j => ?_
  rw [← integral_add, ← integral_indicator₀ ((hS j).inter hA)]
  · exact integral_congr_ae (Eventually.of_forall fun z => by simp)
  · exact ((Integrable.of_bound (hfm j).aestronglyMeasurable ‖f‖ (Eventually.of_forall fun z =>
      f.norm_coe_le_norm _)).indicator₀ ((hS j).inter hA)).sub
        (integrable_mul_bdd hTA (hfm j) fun z => f.norm_coe_le_norm _)
  · exact integrable_mul_bdd hTA (hfm j) fun z => f.norm_coe_le_norm _

/-- A continuous coordinate which converges at almost every sample is the same in the limit. -/
theorem StableTo.coordinate {D : Type} [TopologicalSpace D] [MeasurableSpace D] [BorelSpace D]
    [T2Space D] [SecondCountableTopology D] [TopologicalSpace.PseudoMetrizableSpace D]
    {X : ℕ → Z → E} {L : Z × I → E} (h : StableTo P X L)
    (hX : ∀ j, Measurable (X j)) (hL : Measurable L) {q : E → D} (hq : Continuous q)
    {Y : Z → D} (hY : Measurable Y) {T : Set Z} (hT : NullMeasurableSet T P)
    (hlim : ∀ᵐ z ∂P, z ∈ T → Tendsto (fun j => q (X j z)) atTop (𝓝 (Y z))) :
    ∀ᵐ w ∂(P.prod (volume : Measure I)), w.1 ∈ T → q (L w) = Y w.1 := by
  let _ := TopologicalSpace.pseudoMetrizableSpacePseudoMetric D
  have hfst := Measure.quasiMeasurePreserving_fst (μ := P) (ν := (volume : Measure I))
  have law {A : Set Z} (hA : MeasurableSet A) :
      ((P.prod (volume : Measure I)).restrict (Prod.fst ⁻¹' (T ∩ A))).map (fun w => q (L w)) =
        ((P.prod (volume : Measure I)).restrict (Prod.fst ⁻¹' (T ∩ A))).map (fun w => Y w.1) := by
    have hqL : Measurable fun w => q (L w) := hq.measurable.comp hL
    have hYf : Measurable fun w : Z × I => Y w.1 := hY.comp measurable_fst
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
    rw [integral_map hqL.aemeasurable f.continuous.aestronglyMeasurable,
      integral_map hYf.aemeasurable f.continuous.aestronglyMeasurable]
    have h1 := h.on_events hX (S := fun _ => T) (fun _ => hT) hT hA.nullMeasurableSet
      (Eventually.of_forall fun z => Eventually.of_forall fun j => Iff.rfl)
      (f.compContinuous ⟨q, hq⟩)
    refine tendsto_nhds_unique h1 ?_
    have h2 : Tendsto (fun j => ∫ z in T ∩ A, f (q (X j z)) ∂P) atTop
        (𝓝 (∫ z in T ∩ A, f (Y z) ∂P)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
        (fun j => (f.continuous.measurable.comp (hq.measurable.comp (hX j))).aestronglyMeasurable)
        (integrable_const _) (fun j => Eventually.of_forall fun z => f.norm_coe_le_norm _) ?_
      rw [ae_restrict_iff'₀ (hT.inter hA.nullMeasurableSet)]
      filter_upwards [hlim] with z hz hzT
      exact (f.continuous.tendsto _).comp (hz hzT.1)
    have e : (P.prod (volume : Measure I)).restrict (Prod.fst ⁻¹' (T ∩ A)) =
        (P.restrict (T ∩ A)).prod (volume : Measure I) := by
      conv_rhs => rw [← Measure.restrict_univ (μ := (volume : Measure I)), Measure.prod_restrict]
      congr 1; ext w; simp
    have hm : ((P.restrict (T ∩ A)).prod (volume : Measure I)).map Prod.fst = P.restrict (T ∩ A) := by
      rw [Measure.map_fst_prod]; simp
    have h4 := integral_map (μ := (P.restrict (T ∩ A)).prod (volume : Measure I)) (φ := Prod.fst)
      (f := fun z => f (Y z)) measurable_fst.aemeasurable
      (f.continuous.measurable.comp hY).aestronglyMeasurable
    rw [hm, ← e] at h4
    rw [h4] at h2
    exact h2
  let B := TopologicalSpace.countableBasis D
  have hnull : ∀ U ∈ B, ∀ᵐ w ∂(P.prod (volume : Measure I)),
      w.1 ∈ T → Y w.1 ∈ U → q (L w) ∈ U := by
    intro U hU
    have hUm : MeasurableSet U := (TopologicalSpace.isOpen_of_mem_countableBasis hU).measurableSet
    have h1 := congrArg (fun m : Measure D => m Uᶜ) (law (hY hUm))
    have hqL : Measurable fun w => q (L w) := hq.measurable.comp hL
    have hYf : Measurable fun w : Z × I => Y w.1 := hY.comp measurable_fst
    rw [Measure.map_apply hqL hUm.compl, Measure.map_apply hYf hUm.compl,
      Measure.restrict_apply (hYf hUm.compl)] at h1
    have h0 : (fun w : Z × I => Y w.1) ⁻¹' Uᶜ ∩ Prod.fst ⁻¹' (T ∩ Y ⁻¹' U) = ∅ := by
      ext w; simp only [mem_inter_iff, mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false]
      exact fun hw => hw.1 hw.2.2
    rw [h0, measure_empty, Measure.restrict_apply (hqL hUm.compl)] at h1
    rw [ae_iff]
    refine measure_mono_null ?_ h1
    intro w hw
    simp only [mem_ofPred_eq, not_forall] at hw
    obtain ⟨a, b, c⟩ := hw
    exact ⟨c, a, b⟩
  have hall := (ae_ball_iff (TopologicalSpace.countable_countableBasis D)).2 hnull
  filter_upwards [hall] with w hw hT'
  by_contra hne
  obtain ⟨U, V, hU, hV, hyU, hyV, hd⟩ := t2_separation hne
  obtain ⟨W, hW, hyW, hWV⟩ := (TopologicalSpace.isBasis_countableBasis D).exists_subset_of_mem_open
    hyV hV
  exact Set.disjoint_left.1 hd hyU (hWV (hw W hW hT' hyW))

end CriticalFK.P968
