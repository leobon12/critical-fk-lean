import CriticalFK.S11StatementsLengths
import CriticalFK.S11StatementsGaussian

noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.S11

/-- E6.4-bounds, pp. 99–101. The separator gives the lower bound, route
concatenation the upper bound, and the canonical graph supplies a finite
entry route. from: L6.10-shields, L6.8, shortest-route concatenation. -/
def E6_4_bounds : Prop := ForComparisons fun d J roots K U =>
  ∀ z ∈ K, ∀ V B shields, ShieldAt d J roots U z V B shields →
    ∀ H ∈ shields, ∀ s, ∀ w : WallPoint,
      w.2 ∈ (H.at s).inside ∩ wallTrace (comparisonWalls (J s)) w.1 →
      let δ := d (comparisonWalls (J s)) (roots s)
      let m := shieldMinimum (comparisonWalls (J s)) δ (H.at s) w
      m ≤ δ w.1 ∧ δ w.1 ≤ m ∧ m < ⊤

/-- L6.12-patches, p. 102. Choose finite interior markers for each of the
finitely many geometric configurations. The assembly takes their union;
this is not a bound on all boundary contacts. from: L6.5; X-Jordan. -/
def L6_12_patches : Prop := ∀ (m : ℕ) (U : Fin m → Window)
    (x : Fin m → Sph) (p : Fin m → ℕ → DirectedPortion),
  (∀ i, GeometricFan (U i) (x i) (p i)) →
  ∀ inner outer : Window, IsCompact (closure (points inner)) →
    closure (points inner) ⊆ points outer → IsCompact (closure (points outer)) →
    ∃ A : Fin m → List DirectedPortion,
      (∀ i a, a ∈ A i → IsInteriorMarker (onSphere (U i)) a) ∧
      ∀ i n s t, IsPassage (onSphere inner) (onSphere outer) (p i n) s t →
        ∃ a ∈ A i, Traverses (p i n) a s t

/-- P6.13-source, pp. 102–106. Local agreement from the actual common
source. from: L6.5, U6.protectedRestriction, U6.localVersions. -/
def P6_13_source : Prop := ForMatchedPaths fun _ _ _ _ _ p q s t u v =>
  s = 0 ∧ u = 0 → p.part s t = q.part u v

/-- P6.13-markers, pp. 102–106. Local agreement from interior directed
markers, including first/last gap ends and accumulation of contacts. Only
the single first true-boundary direction is retained in MatchingPortions.
Repair G2 is a proof obligation here, not an extra past/future hypothesis.
from: L6.5, U6.protectedRestriction, U6.localVersions; X-Jordan, X-WW. -/
def P6_13_markers : Prop := ForMatchedPaths fun _ _ _ _ _ p q s t u v =>
  ¬ (s = 0 ∧ u = 0) → p.part s t = q.part u v

end CriticalFK.S11
