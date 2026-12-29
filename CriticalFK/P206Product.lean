import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.Composition.Prod

noncomputable section
open MeasureTheory ProbabilityTheory Set

namespace CriticalFK.P206

/-- Adding a conditionally independent intensity preserves arbitrary a.e.
properties of the first observation. Neither intensity need have finite mass. -/
theorem ae_conditional_product_left
    {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    {μ : Measure A} [SFinite μ] {κ : Kernel A B} [IsSFiniteKernel κ]
    {η : Kernel A C} [IsSFiniteKernel η] {P : A × B → Prop}
    (h : ∀ᵐ x ∂μ.compProd κ, P x) :
    ∀ᵐ x ∂μ.compProd (κ.prod η), P (x.1, x.2.1) := by
  let N := toMeasurable (μ.compProd κ) {x | ¬ P x}
  have hN : MeasurableSet N := measurableSet_toMeasurable _ _
  have hzero : (μ.compProd κ) N = 0 := by
    rw [measure_toMeasurable]
    exact ae_iff.mp h
  have hgood : ∀ᵐ x ∂μ.compProd κ, x ∉ N := by
    simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using hzero
  have hfib := Measure.ae_ae_of_ae_compProd hgood
  have hprod : ∀ᵐ x ∂μ.compProd (κ.prod η), (x.1, x.2.1) ∉ N := by
    apply Measure.ae_compProd_of_ae_ae
      ((measurable_fst.prodMk measurable_snd.fst) hN).compl
    filter_upwards [hfib] with a ha
    rw [Kernel.prod_apply]
    apply (Measure.ae_prod_iff_ae_ae
      ((measurable_const.prodMk measurable_fst) hN).compl).mpr
    filter_upwards [ha] with b hb
    exact Filter.Eventually.of_forall fun _ => hb
  filter_upwards [hprod] with x hx
  by_contra hn
  exact hx (subset_toMeasurable _ _ hn)

/-- The analogous transfer from the second observation. -/
theorem ae_conditional_product_right
    {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    {μ : Measure A} [SFinite μ] {κ : Kernel A B} [IsSFiniteKernel κ]
    {η : Kernel A C} [IsSFiniteKernel η] {P : A × C → Prop}
    (h : ∀ᵐ x ∂μ.compProd η, P x) :
    ∀ᵐ x ∂μ.compProd (κ.prod η), P (x.1, x.2.2) := by
  let N := toMeasurable (μ.compProd η) {x | ¬ P x}
  have hN : MeasurableSet N := measurableSet_toMeasurable _ _
  have hzero : (μ.compProd η) N = 0 := by
    rw [measure_toMeasurable]
    exact ae_iff.mp h
  have hgood : ∀ᵐ x ∂μ.compProd η, x ∉ N := by
    simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using hzero
  have hfib := Measure.ae_ae_of_ae_compProd hgood
  have hprod : ∀ᵐ x ∂μ.compProd (κ.prod η), (x.1, x.2.2) ∉ N := by
    apply Measure.ae_compProd_of_ae_ae
      ((measurable_fst.prodMk measurable_snd.snd) hN).compl
    filter_upwards [hfib] with a ha
    rw [Kernel.prod_apply]
    apply (Measure.ae_prod_iff_ae_ae
      ((measurable_const.prodMk measurable_snd) hN).compl).mpr
    exact Filter.Eventually.of_forall fun _ => ha
  filter_upwards [hprod] with x hx
  by_contra hn
  exact hx (subset_toMeasurable _ _ hn)

end CriticalFK.P206
