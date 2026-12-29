import CriticalFK.P206LocalProduct

/-! A local intensity preserves a Gaussian projection independent of the
field outside its domain. The assertion is an equality of measures, so it
also applies before a finite Palm window has been normalized. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace CriticalFK.P206

/-- Bias by an intensity depending only on the first of two independent
coordinates. The second coordinate keeps its law and independence. -/
theorem independent_intensity_joint
    {X Y Z N : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [MeasurableSpace N]
    (μ : Measure X) [SFinite μ] (R : X → Y) (hR : Measurable R)
    (G : X → N) (hG : Measurable G) [SFinite (μ.map R)]
    (ν : Measure N) [SFinite ν]
    (hjoint : μ.map (fun x => (R x, G x)) = (μ.map R).prod ν)
    (κ : Kernel X Z) [IsSFiniteKernel κ]
    (θ : Kernel Y Z) [IsSFiniteKernel θ]
    (hκ : ∀ᵐ x ∂μ, κ x = θ (R x)) :
    (μ.compProd κ).map (fun x => ((R x.1, x.2), G x.1)) =
      ((μ.map R).compProd θ).prod ν := by
  apply Measure.ext_of_lintegral
  intro f hf
  have hm : Measurable (fun q : Y × N => ∫⁻ z, f ((q.1, z), q.2) ∂θ q.1) :=
    (hf.comp ((measurable_fst.fst.prodMk measurable_snd).prodMk
      measurable_fst.snd)).lintegral_kernel_prod_right'
        (κ := θ.comap Prod.fst measurable_fst)
  have hi : Measurable (fun q : Y × Z => ∫⁻ n, f (q, n) ∂ν) :=
    hf.lintegral_prod_right'
  have hmap : Measurable (fun x : X × Z => ((R x.1, x.2), G x.1)) :=
    ((hR.comp measurable_fst).prodMk measurable_snd).prodMk (hG.comp measurable_fst)
  calc
    _ = ∫⁻ x, ∫⁻ z, f ((R x, z), G x) ∂κ x ∂μ :=
      (lintegral_map hf hmap).trans (Measure.lintegral_compProd (hf.comp hmap))
    _ = ∫⁻ x, ∫⁻ z, f ((R x, z), G x) ∂θ (R x) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hκ] with x hx
      rw [hx]
    _ = ∫⁻ q, ∫⁻ z, f ((q.1, z), q.2) ∂θ q.1
        ∂μ.map (fun x => (R x, G x)) :=
      (lintegral_map hm (hR.prodMk hG)).symm
    _ = ∫⁻ r, ∫⁻ n, ∫⁻ z, f ((r, z), n) ∂θ r ∂ν ∂μ.map R := by
      rw [hjoint, lintegral_prod _ hm.aemeasurable]
    _ = ∫⁻ r, ∫⁻ z, ∫⁻ n, f ((r, z), n) ∂ν ∂θ r ∂μ.map R := by
      apply lintegral_congr
      intro r
      exact lintegral_lintegral_swap
        (hf.comp ((measurable_const.prodMk measurable_snd).prodMk measurable_fst)).aemeasurable
    _ = _ := by
      rw [lintegral_prod _ hf.aemeasurable]
      exact (Measure.lintegral_compProd hi).symm

end CriticalFK.P206
