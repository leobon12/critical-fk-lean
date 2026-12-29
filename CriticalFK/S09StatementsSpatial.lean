import CriticalFK.S09DefsPresentation
import CriticalFK.S09StatementsTopology

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.S09

/-- Explicit general-object interface for the recursive filled-contour
presentation. All finite-accuracy qualifications are retained. In application
localPairs are the fixed-parent slot comparisons; the finite set J separates
stable parents from shrinking siblings, terminal pieces and deep cells.
This contract is NOT built into the raw presentation type. -/
def PresentationInput {x : ℕ → FiniteSample} (p : ComparisonPresentation x) : Prop :=
  Function.Surjective p.quotient ∧
  (∀ z, IsConnected (p.quotient ⁻¹' {z})) ∧
  ContinuousMap.Homotopic (ContinuousMap.id ST3.Sphere) p.quotient ∧
  (∀ n, Function.Surjective (p.source n)) ∧
  (∀ n, ∃ e : Source (x n) ≃ₜ ST3.Sphere, PositivePlacement (x n) e ∧
    ContinuousMap.Homotopic (p.source n) ⟨e.symm, e.symm.continuous⟩) ∧
  (∀ n a, p.data.assignments n a = presentationAssignments p n a) ∧
  (∀ n a, ∃ f, a ∈ p.data.flags n f) ∧
  (∀ n t, ∃ f, Set.range (ST1.flagInclusion (ST1.representative (x n).2.1).1.val t)
    ⊆ p.data.flags n f) ∧
  (∀ a ε, 0 < ε → ∀ᶠ n in atTop, ∀ zw ∈ p.localPairs n a, dist zw.1 zw.2 < ε) ∧
  (∀ ε > 0, {a | ε ≤ Metric.diam (p.data.limitCell a)}.Finite) ∧
  (∀ n u v, LiftedFlagPairs p n u v → ∃ a,
    (p.quotient u, p.quotient v) ∈ p.localPairs n a ∧
    p.quotient u ∈ p.data.limitCell a ∧ p.quotient v ∈ p.data.limitCell a) ∧
  (∀ a ε, 0 < ε → ∀ᶠ n in atTop, ∀ u,
    p.source n u ∈ p.data.cells n a →
      ∃ z ∈ p.data.limitCell a, dist (p.quotient u) z < ε) ∧
  ∀ j ε, 0 < ε → ∀ᶠ n in atTop, ∀ t : ContourTime, ∀ u,
    p.source n u = p.data.observation n j t →
      dist (p.quotient u) (p.data.limitObservation j t) < ε

/-- The finite-accuracy extraction is a conclusion. Large siblings, terminal
pieces and deep cells must all be included in the null family; generation
mesh alone is insufficient. from: L5_8 and exact address containment. -/
def FiniteAccuracyAddress : Prop :=
  ∀ (x : ℕ → FiniteSample) (p : ComparisonPresentation x), PresentationInput p →
    ∀ ε > 0, ∃ J : Finset (List ℕ), ∀ n u v, LiftedFlagPairs p n u v →
      dist (p.quotient u) (p.quotient v) < ε ∨
      ∃ a ∈ J, (p.quotient u, p.quotient v) ∈ p.localPairs n a

/-- U5.16a, pp.79–80: local incidence consistency plus the finite-accuracy
address alternative yields uniform agreement on ALL flags, with no degree
bound. This is the explicit general-presentation version of repair R5.
from: L5_14, U5_B, L5_8, L5_10, L5_11. -/
def U5_16a : Prop :=
  ∀ (x : ℕ → FiniteSample) (p : ComparisonPresentation x),
    PresentationInput p → AssignmentMesh p.data

/-- U5.16b, p.80: continuous comparison maps, dense images, all closed-cell
containments and uniform completed contour/frontier/ring observations.
The guarded total choice is proved successful in the conclusion.
from: U5_16a, L5_8, P5_3. -/
def U5_16b : Prop :=
  ∀ (x : ℕ → FiniteSample) (p : ComparisonPresentation x), PresentationInput p →
    (∀ n, Continuous (comparisonMaps p n)) ∧
    F06.UniformlyNear (fun n u => comparisonMaps p n (p.source n u))
      (fun _ u => p.quotient u) ∧
    F06.DenseImages (comparisonMaps p) ∧
    AssignmentComparison p.data (comparisonMaps p) ∧ SpatialComparison p.data (comparisonMaps p)

/-- E5.3, pp.80–81: every pair of lifts, including arbitrary points in
unexamined interiors, joins with image shrinking to its common limit.
The general compact filled-contour presentation avoids assuming a path
encoding determines its embedded quantum surface.
from: U5_16b, D5_2, P5_3, U5_B, L5_14, L5_8. -/
def E5_3 : Prop :=
  ∀ (x : ℕ → FiniteSample) (p : ComparisonPresentation x), PresentationInput p →
    F06.SequentialLifts (comparisonMaps p)

/-- The common positive degree fixes orientation after nearby-homeomorphism
recovery. All whole-cell and observation errors survive uniform perturbation.
from: central directed interface and side marks, U5_16b, L5_15. -/
def PlacementPromotion : Prop :=
  ∀ (x : ℕ → FiniteSample) (p : ComparisonPresentation x), PresentationInput p →
    ∀ H : ∀ n, Source (x n) ≃ₜ ST3.Sphere,
      F06.UniformlyNear (fun n a => H n a) (comparisonMaps p) →
      ∃ K : ∀ n, Source (x n) ≃ₜ ST3.Sphere,
        (∀ n, PositivePlacement (x n) (K n)) ∧
        F06.UniformlyNear (fun n a => K n a) (comparisonMaps p) ∧
        placedFlagMesh x K ∧ SpatialComparison p.data (fun n a => K n a)

/-- P5.16 topological portion, pp.79–82: orientation-preserving placements
of the ENTIRE actual ST1 flag spheres. The target chart is already part of
the presentation and can have been sampled conditionally on the path data.
from: U5_16a, U5_16b, E5_3, L5_15, PlacementPromotion. -/
def SpatialPlacement : Prop :=
  ∀ (x : ℕ → FiniteSample) (p : ComparisonPresentation x), PresentationInput p →
    ∃ H : ∀ n, Source (x n) ≃ₜ ST3.Sphere,
      (∀ n, PositivePlacement (x n) (H n)) ∧
      F06.UniformlyNear (fun n a => H n a) (comparisonMaps p) ∧
      placedFlagMesh x H ∧ SpatialComparison p.data (fun n a => H n a)

end CriticalFK.S09
