import CriticalFK.P208LayerNoiseFibres

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter IGBlueprint
namespace CriticalFK.P208
open S10

/-- A counted experiment preserves null sets of every readout of its
original sample. No finite expected count is needed. -/
theorem map_compProd_first_ac {X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure X) [SFinite μ] (K : Kernel X Y) [IsSFiniteKernel K]
    {f : X → Z} (hf : Measurable f) :
    (μ.compProd K).map (fun x => f x.1) ≪ μ.map f := by
  apply Measure.AbsolutelyContinuous.mk
  intro S hS hzero
  rw [Measure.map_apply hf hS] at hzero
  have hread : Measurable (fun x : X × Y => f x.1) := hf.comp measurable_fst
  rw [Measure.map_apply hread hS, Measure.compProd_apply (hread hS)]
  calc
    _ = ∫⁻ _ : X, (0 : ENNReal) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hzero] with x hx
      have he : Prod.mk x ⁻¹' ((fun x : X × Y => f x.1) ⁻¹' S) = ∅ := by
        ext y
        simp only [mem_preimage, mem_empty_iff_false, iff_false]
        exact hx
      rw [he, measure_empty]
    _ = 0 := lintegral_zero

/-- The disintegration-based counted law is the actual original
field/layer experiment with its counted mark appended. -/
theorem layerCountJoint_eq {U : Window} (P : Measure (Fld U × Layer))
    [IsFiniteMeasure P] {Z : Type*} [MeasurableSpace Z]
    (K : Kernel (Fld U) Z) [IsSFiniteKernel K] :
    layerCountJoint P K = (P.compProd (K.comap Prod.fst measurable_fst)).map
      (fun x => (x.2, (x.1.2, x.1.1))) := by
  have he := congrArg (fun μ : Measure (Layer × (Fld U × Z)) =>
    μ.map (fun x => (x.2.2, (x.1, x.2.1)))) (marked_layer_disintegration P K)
  rw [Measure.map_map (by fun_prop) (by fun_prop)] at he
  exact he.symm

/-- Almost-everywhere local versions of a counting kernel give exactly
the same marked experiment. -/
theorem layerCountJoint_congr {U : Window} (P : Measure (Fld U × Layer))
    [IsFiniteMeasure P] {Z : Type*} [MeasurableSpace Z]
    (K L : Kernel (Fld U) Z) [IsSFiniteKernel K] [IsSFiniteKernel L]
    (he : K =ᵐ[P.map Prod.fst] L) : layerCountJoint P K = layerCountJoint P L := by
  rw [layerCountJoint_eq, layerCountJoint_eq]
  congr 1
  exact Measure.compProd_congr (ae_of_ae_map measurable_fst.aemeasurable he)

/-- Counting leaves the whole field marginal absolutely continuous.
This statement is on the joint experiment; individual conditional
field laws need not be absolutely continuous. -/
theorem layerCountJoint_field_ac {U : Window} (P : Measure (Fld U × Layer))
    [IsFiniteMeasure P] {Z : Type*} [MeasurableSpace Z]
    (K : Kernel (Fld U) Z) [IsSFiniteKernel K] :
    (layerCountJoint P K).map (fun x => x.2.2) ≪ P.map Prod.fst := by
  rw [layerCountJoint_eq, Measure.map_map (by fun_prop) (by fun_prop)]
  exact map_compProd_first_ac P (K.comap Prod.fst measurable_fst) measurable_fst

/-- Finite expected count depends only on the readout from which the
kernel is evaluated, even when the original sample keeps extra data. -/
theorem counted_joint_finite {X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure X) [SFinite μ] {f : X → Y} (hf : Measurable f)
    (K : Kernel Y Z) [IsSFiniteKernel K]
    [IsFiniteMeasure ((μ.map f).compProd K)] :
    IsFiniteMeasure (μ.compProd (K.comap f hf)) := by
  have he := map_compProd_readout μ hf (K.comap f hf) K
    (ae_of_all _ fun _ => rfl)
  have : IsFiniteMeasure ((μ.compProd (K.comap f hf)).map
      (fun x => (f x.1, x.2))) := by
    rw [he]
    infer_instance
  exact Measure.isFiniteMeasure_of_map
    (f := fun x : X × Z => (f x.1, x.2))
    ((hf.comp measurable_fst).prodMk measurable_snd).aemeasurable

/-- A finite expectation, rather than a uniform bound on the counting
kernel, suffices for the counted field/layer experiment. -/
theorem layerCountJoint_finite_expected {U : Window}
    (P : Measure (Fld U × Layer)) [IsFiniteMeasure P]
    {Z : Type*} [MeasurableSpace Z] (K : Kernel (Fld U) Z) [IsSFiniteKernel K]
    [IsFiniteMeasure ((P.map Prod.fst).compProd K)] :
    IsFiniteMeasure (layerCountJoint P K) := by
  have := counted_joint_finite P measurable_fst K
  rw [layerCountJoint_eq]
  infer_instance

end CriticalFK.P208
