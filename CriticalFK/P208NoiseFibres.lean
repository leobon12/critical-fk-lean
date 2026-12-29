import CriticalFK.P208MarkedLayer
import Mathlib.Probability.Kernel.CompProdEqIff

noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace CriticalFK.P208

/-- A common independent noise can be sampled before the observation or
inside every observation fibre. This identity is unnormalized. -/
theorem compProd_const_prod {Z E Y : Type*}
    [MeasurableSpace Z] [MeasurableSpace E] [MeasurableSpace Y]
    (ν : Measure Z) [SFinite ν] (γ : Measure E) [SFinite γ]
    (κ : Kernel Z Y) [IsSFiniteKernel κ] :
    ν.compProd ((Kernel.const Z γ).prod κ) =
      (γ.prod (ν.compProd κ)).map (fun x => (x.2.1, (x.1, x.2.2))) := by
  apply Measure.ext_of_lintegral
  intro H hH
  have hm : Measurable (fun x : Z × E => ∫⁻ y, H (x.1, (x.2, y)) ∂κ x.1) :=
    (hH.comp (measurable_fst.fst.prodMk
      (measurable_fst.snd.prodMk measurable_snd))).lintegral_kernel_prod_right'
        (κ := κ.comap Prod.fst measurable_fst)
  calc
    _ = ∫⁻ z, ∫⁻ e, ∫⁻ y, H (z, (e, y)) ∂κ z ∂γ ∂ν := by
      rw [Measure.lintegral_compProd hH]
      apply lintegral_congr
      intro z
      rw [Kernel.prod_apply, Kernel.const_apply]
      exact lintegral_prod _ (hH.comp measurable_prodMk_left).aemeasurable
    _ = ∫⁻ e, ∫⁻ z, ∫⁻ y, H (z, (e, y)) ∂κ z ∂ν ∂γ :=
      lintegral_lintegral_swap hm.aemeasurable
    _ = _ := by
      have hperm : Measurable (fun x : E × (Z × Y) =>
          H (x.2.1, (x.1, x.2.2))) := hH.comp (by fun_prop)
      rw [lintegral_map hH (by fun_prop), lintegral_prod _ hperm.aemeasurable]
      apply lintegral_congr
      intro e
      exact (Measure.lintegral_compProd
        (hH.comp (show Measurable (fun x : Z × Y => (x.1, (e, x.2))) by fun_prop))).symm

/-- Mixing fibres with the same independent noise retains independence
from both the mixing parameter and every remaining observation. -/
theorem mixture_noise_product {Z X E Y : Type*}
    [MeasurableSpace Z] [MeasurableSpace X]
    [MeasurableSpace E] [MeasurableSpace Y]
    (ν : Measure Z) [SFinite ν] (κ : Kernel Z X) [IsSFiniteKernel κ]
    (γ : Measure E) [SFinite γ]
    {e : X → E} {r : X → Y} (he : Measurable e) (hr : Measurable r)
    (hp : ∀ᵐ z ∂ν, (κ z).map (fun x => (e x, r x)) =
      γ.prod ((κ z).map r)) :
    (ν.compProd κ).map (fun x => (e x.2, (x.1, r x.2))) =
      γ.prod ((ν.compProd κ).map (fun x => (x.1, r x.2))) := by
  have hκ : κ.map (fun x => (e x, r x)) =ᵐ[ν]
      (Kernel.const Z γ).prod (κ.map r) := by
    filter_upwards [hp] with z hz
    simpa only [Kernel.map_apply _ (he.prodMk hr), Kernel.prod_apply,
      Kernel.const_apply, Kernel.map_apply _ hr] using hz
  have hh := congrArg (fun μ : Measure (Z × (E × Y)) =>
    μ.map (fun x => (x.2.1, (x.1, x.2.2)))) (Measure.compProd_congr hκ)
  rw [compProd_const_prod, Measure.compProd_map hr,
    Measure.compProd_map (he.prodMk hr),
    Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)] at hh
  change (ν.compProd κ).map (fun x => (e x.2, (x.1, r x.2))) =
    (γ.prod ((ν.compProd κ).map (fun x => (x.1, r x.2)))).map id at hh
  rwa [Measure.map_id] at hh

/-- A joint product identity with the observed mark retained gives a
single conull set of product identities in its fibres. Finite kernels
allow restriction to an event without introducing a conditional
probability or a normalization factor. -/
theorem noise_product_in_fibres {Z X E Y : Type*}
    [MeasurableSpace Z] [MeasurableSpace X]
    [MeasurableSpace E] [MeasurableSpace Y]
    [MeasurableSpace.CountableOrCountablyGenerated Z (E × Y)]
    (ν : Measure Z) [IsFiniteMeasure ν] (κ : Kernel Z X) [IsFiniteKernel κ]
    (γ : Measure E) [IsFiniteMeasure γ]
    {e : X → E} {r : X → Y} (he : Measurable e) (hr : Measurable r)
    (hp : (ν.compProd κ).map (fun x => (e x.2, (x.1, r x.2))) =
      γ.prod ((ν.compProd κ).map (fun x => (x.1, r x.2)))) :
    ∀ᵐ z ∂ν, (κ z).map (fun x => (e x, r x)) = γ.prod ((κ z).map r) := by
  have h : ν.compProd (κ.map (fun x => (e x, r x))) =
      ν.compProd ((Kernel.const Z γ).prod (κ.map r)) := by
    rw [compProd_const_prod, Measure.compProd_map hr,
      Measure.compProd_map (he.prodMk hr)]
    have hh := congrArg (fun μ : Measure (E × (Z × Y)) =>
      μ.map (fun x => (x.2.1, (x.1, x.2.2)))) hp
    rw [Measure.map_map (by fun_prop) (by fun_prop)] at hh
    exact hh
  filter_upwards [Kernel.ae_eq_of_compProd_eq h] with z hz
  simpa only [Kernel.map_apply _ (he.prodMk hr), Kernel.prod_apply,
    Kernel.const_apply, Kernel.map_apply _ hr] using hz

end CriticalFK.P208
