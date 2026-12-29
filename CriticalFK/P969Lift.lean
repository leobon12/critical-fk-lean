import CriticalFK.P589Surface
import CriticalFK.P534PrimaryTransport
import CriticalFK.P551Extraction

/-! P969: a raw extraction with an independent tape added to its sample space. The projection preserves the outer
measure of every set, which the stopped source clause needs. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace CriticalFK.P969
open I01

variable {Ω : Type} [MeasurableSpace Ω]

instance seeds_probability : IsProbabilityMeasure seedsLaw := by
  have : IsProbabilityMeasure seedLaw := ⟨by simp [seedLaw]⟩
  unfold seedsLaw
  infer_instance

/-- The same surface on the product with the tapes. -/
def tape (x : RawSurfaceData Ω) : RawSurfaceData (Ω × Seeds) where
  primary := P534.pullPrimary x.primary (x.primary.law.prod seedsLaw) Prod.fst
  sphere z := x.sphere z.1
  height z := x.height z.1

theorem liftRaw_eq (x : RawSurfaceData Ω) (r : ℕ → ℕ) : P551.liftRaw x r = tape (x.restrict r) := rfl

theorem neutral_tape {x : RawSurfaceData Ω} (hx : IsRawChartExtraction x) : IsNeutralEmbedding (tape x) := by
  obtain ⟨hp, hm, -, q, hq, he⟩ := P589.surface_core .free x hx
  have hj := P589.measurable_of_neutral x.primary.law (neutralPast x) (embeddedPart x)
    hm (P589.neutralPast_not_dirac .free x hx) (q.comap Prod.fst measurable_fst) he
  have hf : (x.primary.law.prod seedsLaw).map Prod.fst = x.primary.law := by
    simp [Measure.map_fst_prod]
  refine ⟨q, hq, ?_⟩
  have e1 : (tape x).primary.law.map (fun ω => (neutralPast (tape x) ω, embeddedPart (tape x) ω)) =
      x.primary.law.map (fun ω => (neutralPast x ω, embeddedPart x ω)) := by
    change (x.primary.law.prod seedsLaw).map ((fun ω => (neutralPast x ω, embeddedPart x ω)) ∘ Prod.fst) = _
    rw [← AEMeasurable.map_map_of_aemeasurable (by rwa [hf]) measurable_fst.aemeasurable, hf]
  have e2 : (tape x).primary.law.map (neutralPast (tape x)) = x.primary.law.map (neutralPast x) := by
    change (x.primary.law.prod seedsLaw).map (neutralPast x ∘ Prod.fst) = _
    rw [← Measure.map_map hm measurable_fst, hf]
  rw [e1, e2, he]

theorem raw_tape {x : RawSurfaceData Ω} (hx : IsRawChartExtraction x) : IsRawChartExtraction (tape x) := by
  have hn := neutral_tape hx
  have hX := hx.2.2.2
  have hI := (P589.SurfaceInputMeasurable_of .free Ω x hx).2
  have : IsProbabilityMeasure x.primary.law := (P589.surface_core .free x hx).1
  have hf : (x.primary.law.prod seedsLaw).map Prod.fst = x.primary.law := by
    simp [Measure.map_fst_prod]
  have hout (A : Set Ω) : (x.primary.law.prod seedsLaw) (Prod.fst ⁻¹' A) = x.primary.law A := by
    rw [← prod_univ, Measure.prod_prod, measure_univ, mul_one]
  obtain ⟨⟨⟨hp, hl⟩, h5, h6, h7, h8, h9⟩, h10, -⟩ := hx
  have hlaw : (tape x).primary.law.map (fun ω => ((tape x).sphere ω, (tape x).height ω)) =
      x.primary.law.map (fun ω => (x.sphere ω, x.height ω)) := by
    change (x.primary.law.prod seedsLaw).map ((fun ω => (x.sphere ω, x.height ω)) ∘ Prod.fst) = _
    rw [← Measure.map_map (h5.prodMk h6) measurable_fst, hf]
  exact ⟨⟨⟨P534.primary_pullback x.primary _ Prod.fst measurable_fst Prod.fst_surjective hf hout hp,
      P534.mosaic_pullback x.primary _ Prod.fst measurable_fst hf hl⟩,
    h5.comp measurable_fst, h6.comp measurable_fst, hlaw ▸ h7, hlaw ▸ h8,
    P534.ae_pullback _ _ Prod.fst measurable_fst hf h9⟩,
    fun j => ⟨(h10 j).1.comp measurable_fst, (h10 j).2.comp measurable_fst⟩, hn,
    K15.explored_read hI measurable_fst hf rfl hX⟩

theorem stages_tape {x : RawSurfaceData Ω} (hx : IsRawChartExtraction x) : SameRawStages x (tape x) id := by
  have : IsProbabilityMeasure x.primary.law := (P589.surface_core .free x hx).1
  have hf : (x.primary.law.prod seedsLaw).map Prod.fst = x.primary.law := by
    simp [Measure.map_fst_prod]
  have hm j : Measurable (rawStage x j) := ((P551.sameRawStages_restrict x hx id).2 j).1
  refine ⟨rfl, fun j => ⟨hm j, (hm j).comp measurable_fst, ?_⟩⟩
  change (x.primary.law.prod seedsLaw).map (rawStage x j ∘ Prod.fst) = _
  rw [← Measure.map_map (hm j) measurable_fst, hf]
  rfl

end CriticalFK.P969
