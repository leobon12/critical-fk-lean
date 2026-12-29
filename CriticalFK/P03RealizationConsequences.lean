import CriticalFK.P03SphereLength
import CriticalFK.S02StatementsSphere

/-! Deterministic consequences of the completed-realization fields, followed by
their almost-sure assembly. No open ST2 specification theorem is used. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal
namespace CriticalFK.P03

theorem completed_realization_unique_length {P : ST2.Law} {D : ST2.DGMetric}
    {M : ST2.HMinusOne → ST2.SphereDistance} (h : ST2.CompletedMetricRealization P D M) :
    ∀ᵐ s ∂(P : Measure ST2.State),
      (∀ x y : ST2.Sphere, ST2.internalDistance (M s.1) univ x y =
        ENNReal.ofReal (M s.1 (x, y))) ∧
      ∀ d : ST2.SphereDistance,
        (∀ x ∈ ST2.punctured, ∀ y ∈ ST2.punctured,
          d (x, y) = M s.1 (x, y)) → d = M s.1 := by
  filter_upwards [h.completion, h.intrinsic, h.length] with s hc hi hl
  refine ⟨sphere_length_of_completion _ hc ?_, fun d hd =>
    sphere_extension_unique _ hc d hd⟩
  intro x hx y hy
  exact (hl x hx y hy).symm.trans (hi x hx y hy).symm

/-- The canonical epsilon choice is justified as soon as a realization has
actually been constructed; no uniqueness of off-law versions is needed. -/
theorem criticalMetric_of_exists {D : ST2.DGMetric}
    (h : ∃ M : ST2.HMinusOne → ST2.SphereDistance,
      ST2.CompletedMetricRealization ST2.Pcrit D M) :
    ST2.CompletedMetricRealization ST2.Pcrit D (ST2.criticalMetric D) :=
  Classical.epsilon_spec h

end CriticalFK.P03
