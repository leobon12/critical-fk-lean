import CriticalFK.S12StatementsPrimary

/-! Conditional resampling and its two specified marginals. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace CriticalFK.P664
open S12

lemma conditional_product {T R E : Type*} [MeasurableSpace T]
    [MeasurableSpace R] [MeasurableSpace E] (μ : Measure (T × R)) [SFinite μ]
    (κ : Kernel T E) [IsSFiniteKernel κ] :
    ConditionalProductIdentity μ κ (conditionalRealization μ κ) := by
  intro A B C hA hB hC
  exact Measure.compProd_apply_prod (hA.prod hB) hC

lemma map_compProd_comap {A B C : Type*} [MeasurableSpace A]
    [MeasurableSpace B] [MeasurableSpace C] (μ : Measure A) [SFinite μ]
    (κ : Kernel B C) [IsSFiniteKernel κ] {f : A → B} (hf : Measurable f) :
    (μ ⊗ₘ κ.comap f hf).map (Prod.map f id) = μ.map f ⊗ₘ κ := by
  ext s hs
  have hm : Measurable (Prod.map f (id : C → C)) := hf.prodMap measurable_id
  rw [Measure.map_apply hm hs, Measure.compProd_apply (hm hs), Measure.compProd_apply hs,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hf]
  rfl

theorem U7_2a_of : S12.U7_2a := by
  intro T R E _ _ _ μ ν κ hμ hν hκ h
  have := hμ
  have := hκ
  refine ⟨?_, Measure.fst_compProd _ _, ?_, conditional_product μ κ⟩
  · unfold conditionalRealization
    infer_instance
  · exact (map_compProd_comap μ κ measurable_fst).trans h

#print axioms U7_2a_of
end CriticalFK.P664
