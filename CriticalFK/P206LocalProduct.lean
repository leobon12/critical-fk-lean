import CriticalFK.P206Product
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.MeasureTheory.Integral.Prod

/-! Local observation intensities preserve the conditional field kernel.
The intensities need not be probability kernels. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace CriticalFK.P206

/-- If an observation intensity reads only `R`, conditioning on its mark
does not change the conditional law of the original sample given `R`.
This is an identity of the actual joint measures, before normalization. -/
theorem local_intensity_joint
    {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure X) [SFinite μ] (R : X → Y) (hR : Measurable R)
    [SFinite (μ.map R)]
    (D : Kernel Y X) [IsMarkovKernel D]
    (hD : μ.map (fun x => (R x, x)) = (μ.map R).compProd D)
    (κ : Kernel X Z) [IsSFiniteKernel κ]
    (θ : Kernel Y Z) [IsSFiniteKernel θ]
    (hκ : ∀ᵐ x ∂μ, κ x = θ (R x)) :
    (μ.compProd κ).map (fun x => ((R x.1, x.2), x.1)) =
      ((μ.map R).compProd θ).compProd (D.comap Prod.fst measurable_fst) := by
  apply Measure.ext_of_lintegral
  intro f hf
  have hm : Measurable (fun q : Y × X => ∫⁻ z, f ((q.1, z), q.2) ∂θ q.1) :=
    (hf.comp ((measurable_fst.fst.prodMk measurable_snd).prodMk
      measurable_fst.snd)).lintegral_kernel_prod_right'
        (κ := θ.comap Prod.fst measurable_fst)
  have hi : Measurable (fun q : (Y × Z) => ∫⁻ x, f (q, x) ∂D q.1) :=
    hf.lintegral_kernel_prod_right' (κ := D.comap Prod.fst measurable_fst)
  calc
    _ = ∫⁻ x, ∫⁻ z, f ((R x, z), x) ∂κ x ∂μ := by
      have hmap : Measurable (fun x : X × Z => ((R x.1, x.2), x.1)) :=
        ((hR.comp measurable_fst).prodMk measurable_snd).prodMk measurable_fst
      exact (lintegral_map hf hmap).trans (Measure.lintegral_compProd (hf.comp hmap))
    _ = ∫⁻ x, ∫⁻ z, f ((R x, z), x) ∂θ (R x) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hκ] with x hx
      rw [hx]
    _ = ∫⁻ q, ∫⁻ z, f ((q.1, z), q.2) ∂θ q.1
        ∂μ.map (fun x => (R x, x)) :=
      (lintegral_map hm (hR.prodMk measurable_id)).symm
    _ = ∫⁻ r, ∫⁻ x, ∫⁻ z, f ((r, z), x) ∂θ r ∂D r ∂μ.map R := by
      rw [hD, Measure.lintegral_compProd hm]
    _ = ∫⁻ r, ∫⁻ z, ∫⁻ x, f ((r, z), x) ∂D r ∂θ r ∂μ.map R := by
      apply lintegral_congr
      intro r
      exact lintegral_lintegral_swap
        (hf.comp ((measurable_const.prodMk measurable_snd).prodMk measurable_fst)).aemeasurable
    _ = _ := by
      rw [Measure.lintegral_compProd hf]
      exact (Measure.lintegral_compProd hi).symm

end CriticalFK.P206
