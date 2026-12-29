import CriticalFK.P513Ordinary

/-! P565: ordinary extractions survive a measure-preserving extension. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P565
open I01

def pullback {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (x : OrdinaryData Ω) (μ : Measure Ω') (f : Ω' → Ω) : OrdinaryData Ω' where
  law := μ
  index := x.index
  unit := x.unit
  finite i j := x.finite i j ∘ f
  limit := x.limit ∘ f
  height := x.height ∘ f

theorem extraction_pullback {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (x : OrdinaryData Ω) (hx : IsOrdinaryExtraction x) (μ : Measure Ω')
    (f : Ω' → Ω) (hf : MeasurePreserving f μ x.law) :
    IsOrdinaryExtraction (pullback x μ f) := by
  rcases hx with ⟨hi, hp, hu, hl, hh, ha, hb, hfin, hgeo, hobs, hlim⟩
  have hm {A : Type} [MeasurableSpace A] {g : Ω → A} (hg : Measurable g) :
      μ.map (g ∘ f) = x.law.map g := by
    rw [← Measure.map_map hg hf.measurable, hf.map_eq]
  have hμ : IsProbabilityMeasure μ := by
    have : IsProbabilityMeasure (μ.map f) := hf.map_eq.symm ▸ hp
    exact Measure.isProbabilityMeasure_of_map hf.measurable.aemeasurable
  refine ⟨hi, hμ, hu, hl.comp hf.measurable,
    hh.comp hf.measurable, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change μ.map ((fun ω => (x.limit ω, x.height ω)) ∘ f) ≪ _
    rwa [hm (hl.prodMk hh)]
  · change _ ≪ μ.map ((fun ω => (x.limit ω, x.height ω)) ∘ f)
    rwa [hm (hl.prodMk hh)]
  · intro i j
    exact ⟨(hfin i j).1.comp hf.measurable, (hm (hfin i j).1).trans (hfin i j).2⟩
  · exact hf.quasiMeasurePreserving.ae hgeo
  · intro ξ i j q k
    exact (hobs ξ i j q k).comp hf.measurable
  · intro ξ
    exact hf.quasiMeasurePreserving.ae (hlim ξ)

end CriticalFK.P565

#print axioms CriticalFK.P565.extraction_pullback
