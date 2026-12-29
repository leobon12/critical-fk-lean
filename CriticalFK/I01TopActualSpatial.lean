import CriticalFK.I01StatementsActualSpatial
import CriticalFK.I01StatementsActualFields
import CriticalFK.I01StatementsCoupling
import CriticalFK.P307

/-! Glue for Section 7.4 on the actual maps: Lemma 7.18 and the removal of the central
loop from Proposition 7.19 follow from measurability alone. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.I01

/-- A surface of random size with its block readings is a block extraction, so all
statements of 7.15 to 7.17 apply to it. -/
theorem IsSurfaceBlocks.block {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {T : CostUnits}
    {F : LocalReaders} {L : BlockLimits Ω} (h : IsSurfaceBlocks .free x T F L) :
    IsBlockExtraction x.primary F L :=
  ⟨h.1.1.1,⟨h.2.2.2.1,h.1.2.1⟩,h.2.2.2.2.1,h.2.2.2.2.2.1⟩

theorem L7_18_actual_of (hm : SurfaceInputMeasurable) : L7_18_actual := by
  intro κ Ω _ x _ T hx hl g Ξ C _ _ q _ select hs
  have hX : AEMeasurable (surfaceInput x) x.primary.law := (hm κ Ω x hx).2
  have hV : AEMeasurable (surfaceProfiles g x T) x.primary.law := (hl g).2.1.aemeasurable
  intro primary
  have hp : primary = (x.primary.law.map (surfaceInput x)) ⊗ₘ
      condDistrib (surfaceProfiles g x T) (surfaceInput x) x.primary.law :=
    (compProd_map_condDistrib hX hV).symm
  have : IsProbabilityMeasure (x.primary.law.map (surfaceInput x)) :=
    (Measure.isProbabilityMeasure_map_iff hX).2 inferInstance
  have : IsProbabilityMeasure primary := by rw [hp]; infer_instance
  have := F08.extend_probability primary q
  refine ⟨rfl,S13.L7_18_of _ _ _ hs ?_ P307.U7_4_neutral_of⟩
  have he : F08.extend primary q = ((x.primary.law.map (surfaceInput x)) ⊗ₘ q) ⊗ₘ
      (condDistrib (surfaceProfiles g x T) (surfaceInput x) x.primary.law).comap Prod.fst
        measurable_fst := by
    rw [hp]; exact F08.extend_compProd _ _ _
  unfold S13.L7_18_neutral_profile
  rw [he,Measure.fst_compProd]

/-- A density in the input does not change the conditional law. -/
theorem condDistrib_of_density {A B V Z : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace V] [StandardBorelSpace V] [Nonempty V] [MeasurableSpace Z]
    (μ : Measure A) [IsFiniteMeasure μ] (ν : Measure B) [IsFiniteMeasure ν]
    (S : A → Z) (v : A → V) (S' : B → Z) (v' : B → V) (w : Z → ℝ≥0∞) (hw : Measurable w)
    (hS : AEMeasurable S μ) (hv : AEMeasurable v μ) (hS' : AEMeasurable S' ν)
    (hv' : AEMeasurable v' ν) (h0 : ∀ᵐ a ∂μ, w (S a) ≠ 0)
    (h : ν.map (fun b => (S' b,v' b)) = (μ.map fun a => (S a,v a)).withDensity fun r => w r.1) :
    ∀ᵐ s ∂μ.map S, condDistrib v' S' ν s = condDistrib v S μ s := by
  have hp : (μ.map fun a => (S a,v a)).withDensity (fun r => w r.1) =
      ((μ.map S).withDensity w) ⊗ₘ condDistrib v S μ := by
    rw [← compProd_map_condDistrib hS hv,Measure.withDensity_compProd hw]
  have hf : ν.map S' = (μ.map S).withDensity w := by
    have := congrArg Measure.fst (h.trans hp)
    rwa [Measure.fst_map_prodMk₀ hS' hv',Measure.fst_compProd] at this
  have hae : condDistrib v' S' ν =ᵐ[ν.map S'] condDistrib v S μ := by
    refine condDistrib_ae_eq_of_measure_eq_compProd hS' hv' ?_
    rw [h,hp,hf]
  rw [hf] at hae
  refine (withDensity_absolutelyContinuous' hw.aemeasurable ?_).ae_le hae
  exact (ae_map_iff hS (hw (measurableSet_singleton 0)).compl).2 h0

theorem P7_19_early_actual_of (hm : SurfaceInputMeasurable) (hs : SpatialProfilesMeasurable) :
    P7_19_early_actual := by
  intro Ω _ x _ T hx
  obtain ⟨Ω',_,y,c,c',w,hy,hl,hc,hc',hw,h0,h⟩ := hx.2.2.2.1.2
  obtain ⟨hprob,hX⟩ := hm (.unit x.index) Ω' y hy
  refine ⟨Ω',_,y,c,c',hy,hl,hc,hc',inferInstance,?_⟩
  have hsphere : AEMeasurable (fun ω => ((y.sphere ω).1,c' (y.sphere ω))) y.primary.law :=
    (measurable_fst.prodMk hc').comp_aemeasurable
      ((measurable_fst.comp (measurable_fst.comp measurable_snd)).comp_aemeasurable hX)
  have hv' : Measurable fun ω (g : ReadChart) => surfaceProfiles g y (sizeUnits T x.index) ω :=
    measurable_pi_iff.2 fun g => (hl g).2.1
  exact condDistrib_of_density x.law y.primary.law (fun ω => (x.limit ω,c ω)) _ _ _ w hw
    ((hs Ω x T hx).2.1.prodMk hc).aemeasurable (hs Ω x T hx).2.2.aemeasurable hsphere hv'.aemeasurable
    (h0.mono fun _ h => h.1) h

end CriticalFK.I01
