import CriticalFK.P495Plan

/-! P749: the image of an almost sure property outside a measurable bad set. The failure set
of the predicate is not assumed measurable; the bound is for the outer measure. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace CriticalFK.P749

theorem push_bound {W V : Type*} [MeasurableSpace W] [StandardBorelSpace W]
    [MeasurableSpace V] [MeasurableEq V] (μ : Measure W) [IsFiniteMeasure μ]
    {f : W → V} (hf : Measurable f) {B : Set W} (hB : MeasurableSet B)
    {P : V → Prop} (h : ∀ᵐ w ∂μ, w ∉ B → P (f w)) :
    (μ.map f) {v | ¬ P v} ≤ μ B := by
  have h1 : ∀ᵐ w ∂μ.restrict Bᶜ, P (f w) := (ae_restrict_iff' hB.compl).2 h
  have h2 : ((μ.restrict Bᶜ).map f) {v | ¬ P v} = 0 := ae_iff.1 (P192.ae_map_push hf h1)
  calc (μ.map f) {v | ¬ P v}
      = ((μ.restrict B).map f) {v | ¬ P v} + ((μ.restrict Bᶜ).map f) {v | ¬ P v} := by
        rw [← Measure.add_apply, ← Measure.map_add _ _ hf, Measure.restrict_add_restrict_compl hB]
    _ = ((μ.restrict B).map f) {v | ¬ P v} := by rw [h2, add_zero]
    _ ≤ ((μ.restrict B).map f) univ := measure_mono (subset_univ _)
    _ = μ B := by
        rw [Measure.map_apply hf MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ]

theorem Gap8_of : CriticalFK.P495.Gap8 := by
  intro W V _ _ _ _ μ hμ f hf B hB P h
  exact push_bound μ hf hB h

end CriticalFK.P749

#print axioms CriticalFK.P749.Gap8_of
