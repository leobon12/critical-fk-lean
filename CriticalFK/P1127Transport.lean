import Mathlib.MeasureTheory.Integral.Prod

/-! Transport of a sigma-algebra identity through an independent coordinate. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory
namespace CriticalFK.P1127

/-- If `f` and `g` have the same integrals on all events of `m`, then they have the same
integrals on all events of `m ⊗ Y` under a product law. -/
theorem prod_transport {X Y : Type} {m : MeasurableSpace X} [mX : MeasurableSpace X] [mY : MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hm : m ≤ mX) {f g : X → ℂ}
    (hf : Integrable f μ) (hg : Integrable g μ)
    (he : ∀ E : Set X, MeasurableSet[m] E → (∫ x in E, f x ∂μ) = ∫ x in E, g x ∂μ)
    {D : Set (X × Y)}
    (hD : MeasurableSet[m.comap Prod.fst ⊔ mY.comap Prod.snd] D) :
    (∫ p in D, f p.1 ∂μ.prod ν) = ∫ p in D, g p.1 ∂μ.prod ν := by
  have hle : m.comap Prod.fst ⊔ mY.comap Prod.snd ≤ (inferInstance : MeasurableSpace (X × Y)) :=
    sup_le_sup_right (MeasurableSpace.comap_mono hm) _
  have hDm : MeasurableSet D := hle _ hD
  have hs (y : Y) : MeasurableSet[m] {x | (x, y) ∈ D} := by
    have h : @Measurable X (X × Y) m (m.comap Prod.fst ⊔ mY.comap Prod.snd)
        (fun x => (x, y)) := by
      rw [measurable_iff_comap_le, MeasurableSpace.comap_sup, MeasurableSpace.comap_comp,
        MeasurableSpace.comap_comp]
      exact sup_le (MeasurableSpace.comap_id (m := m)).le (by simp [Function.comp_def])
    exact h hD
  rw [← integral_indicator hDm, ← integral_indicator hDm]
  have hi (u : X → ℂ) (hu : Integrable u μ) :
      Integrable (D.indicator fun p : X × Y => u p.1) (μ.prod ν) :=
    (hu.comp_fst ν).indicator hDm
  rw [integral_prod_symm _ (hi f hf), integral_prod_symm _ (hi g hg)]
  congr 1
  funext y
  have hy := he _ (hs y)
  rw [← integral_indicator (hm _ (hs y)), ← integral_indicator (hm _ (hs y))] at hy
  exact hy

end CriticalFK.P1127
