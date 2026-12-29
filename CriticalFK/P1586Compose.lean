import CriticalFK.P1586Defs

/-! P1586: turned content first, then the touching point: `LocalContents` from its two parts. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1586
open I01 P701 P1432

theorem contentLaw_sfinite {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) [IsFiniteMeasure (fieldInputLaw .marks x)]
    (K : Set ℂ) (U : Window) : SFinite (contentLaw x K U) := by unfold contentLaw; infer_instance

theorem contents_of_parts (hF : FieldInputMeasurable) (h1 : InteriorContents) (h2 : LocalTouch) : LocalContents := by
  intro Ω _ x hx K U hK
  obtain ⟨i0,-,ha,-⟩ := hF .free Ω x hx .marks (by decide)
  have : IsProbabilityMeasure (fieldInputLaw .marks x) := (Measure.isProbabilityMeasure_map_iff ha).2 i0
  have : IsFiniteMeasure (fieldsLaw x) := by unfold fieldsLaw; infer_instance
  have := contentLaw_sfinite x K U
  obtain ⟨ι,hι,ne1,ac1⟩ := h1 Ω x hx K U hK
  obtain ⟨β,hβ,ne2,ac2⟩ := h2 Ω x hx K U hK
  refine ⟨(ι ⊗ₖ β).map Prod.snd,inferInstance,?_,?_⟩
  · filter_upwards [ne1, Measure.ae_ae_of_ae_compProd (ac1.ae_le ne2)] with F h3 h4 hw h0
    have hz : (ι ⊗ₖ β) (S16.localFields U F) univ = 0 := by
      have := congrArg (fun m : Measure Content => m univ) h0
      simpa [Kernel.map_apply _ measurable_snd, Measure.map_apply measurable_snd MeasurableSet.univ] using this
    rw [Kernel.compProd_apply MeasurableSet.univ,
      lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left' MeasurableSet.univ _)] at hz
    have : NeZero (ι (S16.localFields U F)) := ⟨h3 hw⟩
    have h4' : ∀ᵐ c ∂ι (S16.localFields U F), β (S16.localFields U F,c) ≠ 0 := h4
    obtain ⟨c,h5,h6⟩ := (h4'.and hz).exists
    exact h5 (Measure.measure_univ_eq_zero.1 (by simpa using h6))
  · refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
    have mA : MeasurableSet {p : (Fields × Content) × Content | (p.1.1,p.2) ∈ A} :=
      (by fun_prop : Measurable fun p : (Fields × Content) × Content => (p.1.1,p.2)) hA
    have h3 : ((contentLaw x K U).map fun r => ((r.1,turned r.2),r.2)) {p | (p.1.1,p.2) ∈ A} = 0 := by
      have hm : Measurable fun r : Fields × Content => ((r.1,turned r.2),r.2) :=
        (measurable_fst.prodMk (turned_measurable.comp measurable_snd)).prodMk measurable_snd
      rw [Measure.map_apply hm mA]
      exact h0
    have h4 := (ac1.compProd_left (β.comap (nearRead U) (nearRead_measurable U))) (ac2 h3)
    rw [compProd_null_iff mA] at h4
    rw [compProd_null_iff hA]
    filter_upwards [Measure.ae_ae_of_ae_compProd h4] with F h5
    have mB : MeasurableSet (Prod.mk F ⁻¹' A) := measurable_prodMk_left hA
    rw [Kernel.comap_apply, Kernel.map_apply' _ measurable_snd _ mB, Kernel.compProd_apply (measurable_snd mB),
      lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left' (measurable_snd mB) _)]
    exact h5

end CriticalFK.P1586

#print axioms CriticalFK.P1586.contents_of_parts
