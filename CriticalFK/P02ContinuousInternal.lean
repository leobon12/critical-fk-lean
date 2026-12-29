import CriticalFK.P02MetricInput
import SLUMetricAPI2

/-! Continuous codes for the reference internal metrics, on arbitrary open sets. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal
namespace CriticalFK.P02

/-- The literal planar length axiom agrees with the general length-space API
when all distances are finite. -/
theorem lengthSpace_of_finite
    (d : SupercriticalLQGUniqueness.LSCMetric) (hl : d.IsLengthSpace)
    (hf : ∀ x y : ℂ, d.1 (x, y) < ∞) :
    LQGMetric.MetricGeometry.IsLengthSpace d.Space := by
  rw [LQGMetric.MetricGeometry.isLengthSpace_iff_curves]
  intro x y ε hε
  obtain ⟨p, a, b, hp, hx, hy, he⟩ := hl x y (hf x y) ε hε
  exact ⟨d.pt ∘ p, a, b, hp.1, hp.2, hx, hy, he⟩

/-- Internal distances are continuous even if the open set is disconnected. -/
theorem continuous_internal
    (d : SupercriticalLQGUniqueness.LSCMetric) (hl : d.IsLengthSpace)
    (hf : ∀ x y : ℂ, d.1 (x, y) < ∞) (ht : IsHomeomorph d.pt)
    (U : Window) : Continuous (d.internal U) := by
  let f : U → d.pt '' (U : Set ℂ) := fun z => ⟨d.pt z, z, z.2, rfl⟩
  have hm : Continuous f := (ht.continuous.comp continuous_subtype_val).subtype_mk _
  have hi := LQGMetric.MetricGeometry.InternalSpace.continuous_internalEDist
    (lengthSpace_of_finite d hl hf) (ht.isOpenMap _ U.isOpen)
  have hc := hi.comp ((hm.comp continuous_fst).prodMk (hm.comp continuous_snd))
  change Continuous (fun p : U × U => d.internal U p)
  simp_rw [d.internal_eq_internalEDist]
  exact hc

/-- One conull event supplies a continuous internal metric for every chosen window. -/
theorem reference_continuous_internal
    (ξ : Ioi (0 : ℝ)) (D : DGMetric) (hD : IsCriticalDG ξ D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → LQGMetric.DistC) (hh : LQGMetric.IsGFFPlusCont h P) :
    ∀ᵐ ω ∂P, ∀ U : Window, Continuous ((D (h ω)).internal U) := by
  filter_upwards [reference_length ξ D hD P h hh,
    P01.critical_topology hD.1 hD.2 P h hh] with ω hl ht
  exact fun U => continuous_internal _ hl ht.1 ht.2 U

end CriticalFK.P02
