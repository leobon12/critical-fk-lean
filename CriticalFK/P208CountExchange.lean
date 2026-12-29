import CriticalFK.P208FiniteVersion
import CriticalFK.P208NoiseFibres

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
namespace CriticalFK.P208

/-- An almost everywhere constant kernel leaves its source unchanged;
the count's total mass stays on the mark factor. -/
theorem constant_count_product {X Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Z]
    (μ : Measure X) [IsProbabilityMeasure μ] (K : Kernel X Z) [IsSFiniteKernel K]
    {ν : Measure Z} [IsFiniteMeasure ν] (he : ∀ᵐ x ∂μ, K x = ν) :
    μ.compProd K = μ.prod (μ.compProd K).snd := by
  have hh : μ.compProd K = μ.prod ν := by
    rw [← Measure.compProd_const]
    exact Measure.compProd_congr he
  rw [hh, Measure.snd_prod]

/-- In every mixing fibre, an independent counted mark may be read
before the field. Both the mixing record and mark are retained. -/
theorem count_exchange {A X Z : Type*}
    [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace Z]
    (μ : Measure A) [SFinite μ]
    (κ : Kernel A X) [IsSFiniteKernel κ]
    (Γ : Kernel A (X × Z)) [IsSFiniteKernel Γ]
    (hp : ∀ᵐ a ∂μ, Γ a = (κ a).prod (Γ a).snd) :
    (μ.compProd Γ).map (fun x => ((x.1, x.2.2), x.2.1)) =
      (μ.compProd (Γ.map Prod.snd)).compProd (κ.comap Prod.fst measurable_fst) := by
  apply Measure.ext_of_lintegral
  intro H hH
  have hm : Measurable (fun x : A × Z => ∫⁻ y, H (x, y) ∂κ x.1) :=
    hH.lintegral_kernel_prod_right' (κ := κ.comap Prod.fst measurable_fst)
  have hperm : Measurable (fun x : A × (X × Z) => H ((x.1, x.2.2), x.2.1)) :=
    hH.comp (by fun_prop)
  rw [lintegral_map hH (by fun_prop), Measure.lintegral_compProd hperm,
    Measure.lintegral_compProd hH]
  simp only [Kernel.comap_apply]
  rw [Measure.lintegral_compProd hm]
  apply lintegral_congr_ae
  filter_upwards [hp] with a ha
  rw [Kernel.map_apply _ measurable_snd]
  change (∫⁻ x, H ((a, x.2), x.1) ∂Γ a) =
    ∫⁻ z, ∫⁻ y, H ((a, z), y) ∂κ a ∂(Γ a).snd
  conv_lhs => rw [ha]
  exact lintegral_prod_symm _ (hH.comp (by fun_prop)).aemeasurable

end CriticalFK.P208
