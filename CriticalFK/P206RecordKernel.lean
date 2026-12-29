import CriticalFK.P206Disintegrate
import Mathlib.Probability.Kernel.Composition.Lemmas

/-! Restriction and readout of a conditional kernel, with the actual
sigma-finite observation marginal retained. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace CriticalFK.P206

theorem restrict_compProd_record
    {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z]
    (ν : Measure Y) [SFinite ν] (K : Kernel Y Z) [IsSFiniteKernel K]
    {E : Set Y} (hE : MeasurableSet E) :
    (ν.compProd K).restrict (E ×ˢ univ) = (ν.restrict E).compProd K := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [Measure.setLIntegral_compProd hf hE MeasurableSet.univ,
    Measure.lintegral_compProd hf]
  simp only [Measure.restrict_univ]

theorem record_kernel_restrict
    {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure X) (R : X → Y) (H : X → Z)
    (hR : Measurable R) (hH : AEMeasurable H μ) [SFinite (μ.map R)]
    (K : Kernel Y Z) [IsMarkovKernel K]
    (hj : μ.map (fun x => (R x, H x)) = (μ.map R).compProd K)
    {E : Set Y} (hE : MeasurableSet E) :
    (μ.restrict (R ⁻¹' E)).map (fun x => (R x, H x)) =
      ((μ.restrict (R ⁻¹' E)).map R).compProd K := by
  have he : (fun x => (R x, H x)) ⁻¹' (E ×ˢ univ) = R ⁻¹' E := by
    ext x; simp
  rw [← Measure.restrict_map hR hE]
  rw [← he, ← Measure.restrict_map_of_aemeasurable (hR.aemeasurable.prodMk hH)
    (hE.prod MeasurableSet.univ), hj, restrict_compProd_record _ _ hE]

theorem record_kernel_map
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [MeasurableSpace W]
    (μ : Measure X) (R : X → Y) (H : X → Z)
    (hR : Measurable R) (hH : AEMeasurable H μ) [SFinite (μ.map R)]
    (K : Kernel Y Z) [IsMarkovKernel K]
    (hj : μ.map (fun x => (R x, H x)) = (μ.map R).compProd K)
    {f : Z → W} (hf : Measurable f) :
    μ.map (fun x => (R x, f (H x))) = (μ.map R).compProd (K.map f) := by
  rw [Measure.compProd_map hf, ← hj,
    AEMeasurable.map_map_of_aemeasurable (measurable_id.prodMap hf).aemeasurable
      (hR.aemeasurable.prodMk hH)]
  rfl

end CriticalFK.P206
