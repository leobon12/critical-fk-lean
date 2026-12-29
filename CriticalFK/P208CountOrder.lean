import CriticalFK.P208CountedLift
import CriticalFK.P208LoopPiece

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open IGBlueprint hiding Wall
namespace CriticalFK.P208
open S10 P202

/-- An almost measurable readout may be used before a counting kernel.
The exceptional source values remain null after counting. -/
theorem map_compProd_ae_readout {X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure X) [IsFiniteMeasure μ] {f : X → Y} (hf : AEMeasurable f μ)
    (κ : Kernel X Z) [IsSFiniteKernel κ] (θ : Kernel Y Z) [IsSFiniteKernel θ]
    (he : ∀ᵐ x ∂μ, κ x = θ (f x)) :
    (μ.compProd κ).map (fun x => (f x.1, x.2)) = (μ.map f).compProd θ := by
  have hj : ∀ᵐ x ∂μ.compProd κ, (f x.1, x.2) = (hf.mk f x.1, x.2) :=
    (ae_compProd_fst_of_ae κ hf.ae_eq_mk).mono fun x hx => Prod.ext hx rfl
  rw [Measure.map_congr hj]
  have he' : ∀ᵐ x ∂μ, κ x = θ (hf.mk f x) := by
    filter_upwards [he, hf.ae_eq_mk] with x hx hfx
    rwa [← hfx]
  rw [map_compProd_readout μ hf.measurable_mk κ θ he',
    ← Measure.map_congr hf.ae_eq_mk]

theorem kernel_compProd_comap_fst {X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (κ : Kernel X Y) [IsSFiniteKernel κ] (η : Kernel X Z) [IsSFiniteKernel η] :
    κ.compProd (η.comap Prod.fst measurable_fst) = κ.prod η := by
  ext x S hS
  rw [Kernel.compProd_apply hS, Kernel.prod_apply' κ η x hS]
  rfl

/-- Two sigma-finite counts of the same source may be taken in either
order. No normalization or finite-mass cap is introduced. -/
theorem count_order_swap {X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure X) [SFinite μ]
    (κ : Kernel X Y) [IsSFiniteKernel κ] (η : Kernel X Z) [IsSFiniteKernel η] :
    ((μ.compProd κ).compProd (η.comap Prod.fst measurable_fst)).map
      (fun x => ((x.1.1, x.2), x.1.2)) =
        (μ.compProd η).compProd (κ.comap Prod.fst measurable_fst) := by
  have hm : Measurable (fun x : (X × Y) × Z => ((x.1.1, x.2), x.1.2)) := by fun_prop
  rw [← Measure.compProd_assoc, kernel_compProd_comap_fst,
    ← Measure.compProd_assoc, kernel_compProd_comap_fst,
    Measure.map_map hm MeasurableEquiv.prodAssoc.symm.measurable]
  change (μ.compProd (κ.prod η)).map
    (MeasurableEquiv.prodAssoc.symm ∘ Prod.map id Prod.swap) = _
  rw [← Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
    (measurable_id.prodMap measurable_swap), ← Measure.compProd_map measurable_swap,
    Kernel.map_prod_swap]

/-- The finite wall-Palm lift law can be formed directly from the
auxiliary-field loop intensity, forgetting only the original enumeration. -/
theorem jl_eq_intensity_map (hb : S10.U6_1b) (p : Bool)
    {E : Set Wall} (hE : MeasurableSet E) :
    jl p E = (auxiliaryLaw.compProd ((loopIntensity p).restrict hE)).map
      (fun x => (x.2, liftAtWall x.1 x.2)) := by
  let : IsSFiniteKernel (loopIntensity p) := (hb p).2.2.2.1.1
  have hπ : Measurable (fun x : PalmSample => (x.1.1, x.2)) :=
    measurable_fst.fst.prodMk measurable_snd
  have hi : auxiliaryLaw.compProd ((loopIntensity p).restrict hE) =
      ((cam p).restrict (Prod.snd ⁻¹' E)).map (fun x => (x.1.1, x.2)) := by
    rw [compProd_restrict_right, (hb p).2.2.2.1.2,
      Measure.restrict_map hπ (measurable_snd hE)]
    rfl
  have hm : AEMeasurable (fun x : AuxiliaryField × Wall => (x.2, liftAtWall x.1 x.2))
      (auxiliaryLaw.compProd ((loopIntensity p).restrict hE)) := by
    rw [compProd_restrict_right]
    exact (measurable_snd.aemeasurable.prodMk (loop_intensity_lift_aem hb p)).restrict
  rw [hi] at hm ⊢
  rw [AEMeasurable.map_map_of_aemeasurable hm hπ.aemeasurable]
  rfl

theorem intensity_window_finite (hb : S10.U6_1b) (p : Bool)
    {E : Set Wall} (hE : MeasurableSet E)
    (hfin : cam p (Prod.snd ⁻¹' E) < ⊤) :
    IsFiniteMeasure (auxiliaryLaw.compProd ((loopIntensity p).restrict hE)) := by
  let : IsSFiniteKernel (loopIntensity p) := (hb p).2.2.2.1.1
  have : IsFiniteMeasure ((cam p).restrict (Prod.snd ⁻¹' E)) :=
    ⟨by rwa [Measure.restrict_apply_univ]⟩
  rw [compProd_restrict_right, (hb p).2.2.2.1.2,
    Measure.restrict_map (measurable_fst.fst.prodMk measurable_snd) (measurable_snd hE)]
  change IsFiniteMeasure (((cam p).restrict (Prod.snd ⁻¹' E)).map
    (fun x => (x.1.1, x.2)))
  infer_instance

/-- Appending the second count to the normalized parent lift is exactly
a readout of the original two-count experiment. The relative lift is
therefore a retained observation, not an extra sampled random variable. -/
theorem counted_jl_eq_map (hb : S10.U6_1b) (p q : Bool)
    {E F : Set Wall} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hfin : cam p (Prod.snd ⁻¹' E) < ⊤) :
    (jl p E).compProd ((realLiftCount q hF).comap Prod.snd measurable_snd) =
      ((auxiliaryLaw.compProd ((loopIntensity p).restrict hE)).compProd
        ((finitePart ((loopIntensity q).restrict hF)).comap Prod.fst measurable_fst)).map
          (fun x => ((x.1.2, liftAtWall x.1.1 x.1.2), x.2)) := by
  let : IsSFiniteKernel (loopIntensity p) := (hb p).2.2.2.1.1
  let := intensity_window_finite hb p hE hfin
  let μ := auxiliaryLaw.compProd ((loopIntensity p).restrict hE)
  have hm : AEMeasurable (fun x : AuxiliaryField × Wall => (x.2, liftAtWall x.1 x.2)) μ := by
    dsimp only [μ]
    rw [compProd_restrict_right]
    exact (measurable_snd.aemeasurable.prodMk (loop_intensity_lift_aem hb p)).restrict
  have hv : ∀ᵐ x ∂μ, reduceField commonPeriod (liftAtWall x.1 x.2) = x.1 := by
    dsimp only [μ]
    rw [compProd_restrict_right]
    exact ae_restrict_of_ae ((ae_loop_intensity_valid hb p).mono fun x hx => hx.2.1)
  rw [jl_eq_intensity_map hb p hE]
  symm
  apply map_compProd_ae_readout μ hm
  filter_upwards [hv] with x hx
  change finitePart ((loopIntensity q).restrict hF) x.1 =
    finitePart ((loopIntensity q).restrict hF)
      (reduceField commonPeriod (liftAtWall x.1 x.2))
  rw [hx]

end CriticalFK.P208
