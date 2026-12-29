import CriticalFK.P208NoiseFibres
import CriticalFK.P208LoopPiece

noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace CriticalFK.P208

/-- Restriction by a retained observation preserves the noise product
law, with the mass of the restriction left on the observation factor. -/
theorem noise_product_restrict_observation {X E Y : Type*}
    [MeasurableSpace X] [MeasurableSpace E] [MeasurableSpace Y]
    {μ : Measure X} [SFinite μ] {γ : Measure E} [SFinite γ]
    {e : X → E} {r : X → Y} (he : Measurable e) (hr : Measurable r)
    (hp : μ.map (fun x => (e x, r x)) = γ.prod (μ.map r))
    {S : Set Y} (hS : MeasurableSet S) :
    (μ.restrict (r ⁻¹' S)).map (fun x => (e x, r x)) =
      γ.prod ((μ.restrict (r ⁻¹' S)).map r) := by
  have hh := congrArg (fun ν : Measure (E × Y) => ν.restrict (Prod.snd ⁻¹' S)) hp
  rw [Measure.restrict_map (he.prodMk hr) (measurable_snd hS)] at hh
  have hs : (Prod.snd ⁻¹' S : Set (E × Y)) = univ ×ˢ S := by ext x; simp
  rw [hs, ← Measure.prod_restrict, Measure.restrict_univ,
    Measure.restrict_map hr hS] at hh
  have hpre : (fun x => (e x, r x)) ⁻¹' (univ ×ˢ S) = r ⁻¹' S := by ext x; simp
  rwa [hpre] at hh

/-- Any measurable readout of the retained observations remains
independent of the same noise. -/
theorem noise_product_readout {X E Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace E]
    [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : Measure X} [SFinite μ] {γ : Measure E} [SFinite γ]
    {e : X → E} {r : X → Y} (he : Measurable e) (hr : Measurable r)
    (hp : μ.map (fun x => (e x, r x)) = γ.prod (μ.map r))
    {f : Y → Z} (hf : Measurable f) :
    μ.map (fun x => (e x, f (r x))) = γ.prod (μ.map (f ∘ r)) := by
  have hh := congrArg (fun ν : Measure (E × Y) => ν.map (Prod.map id f)) hp
  rw [Measure.map_map (measurable_id.prodMap hf) (he.prodMk hr),
    ← Measure.map_prod_map _ _ measurable_id hf, Measure.map_id,
    Measure.map_map hf hr] at hh
  exact hh

/-- Restricting a joint measure on its second coordinate restricts the
conditional measures, without changing the base measure or normalizing.
Thus joint noise factorization descends on a common conull set. -/
theorem noise_product_restricted_fibres {Z X E Y : Type*}
    [MeasurableSpace Z] [MeasurableSpace X]
    [MeasurableSpace E] [MeasurableSpace Y]
    [MeasurableSpace.CountableOrCountablyGenerated Z (E × Y)]
    (ν : Measure Z) [IsFiniteMeasure ν] (κ : Kernel Z X) [IsFiniteKernel κ]
    {μ : Measure (Z × X)} (hdis : ν.compProd κ = μ)
    (γ : Measure E) [IsFiniteMeasure γ]
    {S : Set X} (hS : MeasurableSet S)
    {e : X → E} {r : X → Y} (he : Measurable e) (hr : Measurable r)
    (hp : (μ.restrict (Prod.snd ⁻¹' S)).map (fun x => (e x.2, (x.1, r x.2))) =
      γ.prod ((μ.restrict (Prod.snd ⁻¹' S)).map (fun x => (x.1, r x.2)))) :
    ∀ᵐ z ∂ν, ((κ z).restrict S).map (fun x => (e x, r x)) =
      γ.prod (((κ z).restrict S).map r) := by
  have hh := noise_product_in_fibres ν (κ.restrict hS) γ he hr
    (by rwa [compProd_restrict_right, hdis])
  simpa only [Kernel.restrict_apply] using hh

/-- Restricting the mixing measure restricts the joint law on the
retained first coordinate. -/
theorem restrict_compProd_left {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure X) [SFinite ν] (κ : Kernel X Y) [IsSFiniteKernel κ]
    {S : Set X} (hS : MeasurableSet S) :
    (ν.restrict S).compProd κ = (ν.compProd κ).restrict (Prod.fst ⁻¹' S) := by
  ext A hA
  rw [Measure.compProd_apply hA, Measure.restrict_apply hA,
    Measure.compProd_apply (hA.inter (measurable_fst hS)), ← lintegral_indicator hS]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx]
    congr 1
    ext y
    simp [hx]
  · rw [indicator_of_notMem hx]
    have he : Prod.mk x ⁻¹' (A ∩ Prod.fst ⁻¹' S) = ∅ := by
      ext y
      simp [hx]
    rw [he, measure_empty]

end CriticalFK.P208
