import CriticalFK.F13Readout

open Set Filter Topology TopologicalSpace MeasureTheory

namespace CriticalFK.F13

local instance : SecondCountableTopology ST3.GraphPoint :=
  ST3.graphPoint_product_homeomorph.choose.secondCountableTopology

theorem embeddedData_mk_measurable {Ω : Type*} [MeasurableSpace Ω]
    {f : Ω → ST3.AreaMeasure × ST3.DistanceGraph} (hf : Measurable f)
    (h : ∀ ω, ∃ X : CompactMM.{0}, RepresentsEmbedded (f ω).1 (f ω).2 X) :
    Measurable (fun ω => (⟨f ω, h ω⟩ : EmbeddedData)) := by
  have hm : embeddedDataMeasurable = MeasurableSpace.comap Subtype.val
      (inferInstance : MeasurableSpace (ST3.AreaMeasure × ST3.DistanceGraph)) := by
    change borel {p : ST3.AreaMeasure × ST3.DistanceGraph //
      ∃ X : CompactMM.{0}, RepresentsEmbedded p.1 p.2 X} = _
    rw [borel_comap, ← BorelSpace.measurable_eq]
  change @Measurable _ _ _ embeddedDataMeasurable _
  rw [hm]
  exact hf.subtype_mk

/-- The actual quotient class is Borel whenever its embedded area and graph
are Borel data. The choice of carriers need not itself be measurable. -/
theorem toGHPspace_measurable_of_embedded_core {Ω : Type*} [MeasurableSpace Ω]
    (a : Ω → ST3.AreaMeasure) (K : Ω → ST3.DistanceGraph) (X : Ω → CompactMM.{0})
    (ha : Measurable a) (hK : Measurable K)
    (hrep : ∀ ω, RepresentsEmbedded (a ω) (K ω) (X ω)) :
    Measurable (fun ω => toGHPspace (X ω)) := by
  let d (ω : Ω) : EmbeddedData := ⟨(a ω, K ω), X ω, hrep ω⟩
  have hm : Measurable d := embeddedData_mk_measurable (ha.prodMk hK) _
  have he : (fun ω => toGHPspace (X ω)) = embeddedReadout ∘ d := by
    funext ω
    exact (embeddedReadout_eq (d ω) (X ω) (hrep ω)).symm
  rw [he]
  exact embeddedReadout_measurable_core.comp hm

/-- An almost-sure representation has a genuine measurable version of its GHP
class. This uses validity on the sample space, even if the validity set in the
data space has not been shown Borel. -/
theorem exists_measurable_toGHPspace_core {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) (a : Ω → ST3.AreaMeasure) (K : Ω → ST3.DistanceGraph)
    (X : Ω → CompactMM.{0}) (ha : Measurable a) (hK : Measurable K)
    (hrep : ∀ᵐ ω ∂(P : Measure Ω), RepresentsEmbedded (a ω) (K ω) (X ω)) :
    ∃ g : Ω → GHPspace.{0}, Measurable g ∧
      ∀ᵐ ω ∂(P : Measure Ω), g ω = toGHPspace (X ω) := by
  let T : Set (ST3.AreaMeasure × ST3.DistanceGraph) :=
    {p | ∃ X : CompactMM.{0}, RepresentsEmbedded p.1 p.2 X}
  have hT : ∀ᵐ ω ∂(P : Measure Ω), (a ω, K ω) ∈ T :=
    hrep.mono fun ω h => ⟨X ω, h⟩
  have hne : T.Nonempty := by obtain ⟨ω, hω⟩ := hT.exists; exact ⟨_, hω⟩
  obtain ⟨f, hf, hfr, hfe⟩ := (ha.prodMk hK).aemeasurable.exists_ae_eq_range_subset hT hne
  let d (ω : Ω) : EmbeddedData := ⟨f ω, hfr ⟨ω, rfl⟩⟩
  refine ⟨embeddedReadout ∘ d, embeddedReadout_measurable_core.comp
    (embeddedData_mk_measurable hf _), ?_⟩
  filter_upwards [hfe, hrep] with ω he hr
  apply embeddedReadout_eq
  change RepresentsEmbedded (f ω).1 (f ω).2 (X ω)
  rw [← he]
  exact hr

end CriticalFK.F13
