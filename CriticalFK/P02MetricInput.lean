import CriticalFK.P01Topology
import CriticalFK.P02Reference
import CriticalFK.P02ReferenceCovariance
import CriticalFK.S02StatementsMetric

/-! The full critical metric input, with both topology conventions identified. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal
namespace CriticalFK.P02

theorem hasEuclideanTopology_of_homeomorph
    (d : SupercriticalLQGUniqueness.LSCMetric) (hd : IsHomeomorph d.pt) :
    HasEuclideanTopology d := by
  intro A
  have ho : IsOpen A ↔ IsOpen (show Set d.Space from A) := by
    constructor
    · intro hA
      have he : d.pt '' A = (show Set d.Space from A) := by
        ext x
        exact ⟨fun ⟨y, hy, he⟩ => he ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
      rw [← he]
      exact hd.isOpenMap A hA
    · intro hA
      exact hd.continuous.isOpen_preimage A hA
  rw [ho, EMetric.isOpen_iff]
  simp only [Metric.eball, edist_comm]
  rfl

theorem critical_finite_topology (ξ : Ioi (0 : ℝ)) (D : DGMetric)
    (hD : IsCriticalDG ξ D) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → LQGMetric.DistC)
    (hh : LQGMetric.IsGFFPlusCont h P) :
    ∀ᵐ ω ∂P, (∀ x y : ℂ, (D (h ω)).1 (x, y) < ∞) ∧
      HasEuclideanTopology (D (h ω)) := by
  filter_upwards [P01.critical_topology hD.1 hD.2 P h hh] with ω hω
  exact ⟨hω.1, hasEuclideanTopology_of_homeomorph _ hω.2⟩

/-- All five clauses, without any upstream statement hypothesis. -/
theorem U2_6_metric_input_of : CriticalFK.S02.U2_6_metric_input := by
  refine ⟨P01.exists_critical_metric, ?_, ?_, reference_similarity, reference_all_constants⟩
  · intro ξ D hD Ω _ P _ h hh
    filter_upwards [P01.critical_topology hD.1 hD.2 P h hh] with ω hω
    exact ⟨hω.1, hω.2, hasEuclideanTopology_of_homeomorph _ hω.2⟩
  · intro ξ D hD Ω _ P _ h hh
    exact P01.critical_log_modulus hD.1 hD.2 P h hh

end CriticalFK.P02
