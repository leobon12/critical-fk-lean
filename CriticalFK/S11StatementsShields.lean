import CriticalFK.S11DefsComparison

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.S11

/-- The common quantifier convention. Only individual conditional marginals
are imposed; no independence or joint conditional Gaussian law is presumed.
The graph reader has exactly its defining shortest-route property. -/
def ForComparisons
    (F : DepthReader → ExtensionArray → (ℕ → ℕ) → Set ℂ → Window → Prop) : Prop :=
  ∀ (d : DepthReader), IsGraphDepth d → ∀ (K : Set ℂ) (U : Window) (p q : Sph),
    Buffered K U p q →
    ∀ κ : Kernel (S10.LocalAuxiliaryField U) ExtensionArray,
      ConditionalMarginals U κ →
      ∀ᵐ x ∂S10.auxiliaryLaw.map (S10.localField U), ∀ᵐ J ∂κ x,
        ∀ roots : ℕ → ℕ, (∀ s, RingSeparates (J s) (roots s) p q) → F d J roots K U

/-- L6.10, pp. 99–101. Around every observation point there is a common
internal hierarchy or finitely many sided shields, with the exact depth
formula and only finitely many arrays modulo independent even shifts.
Repair G1: same-wall interception is an explicit part of the conclusion;
on-wall points use separate side charts. from: P6.1, L6.5, L6.8, L6.9; X-Jordan. -/
def L6_10 : Prop := ForComparisons LocalShields

/-- L6.10-shields, pp. 99–101. Finite common shield construction, including
the same-wall separator and finite reachability; this is the substantive G1
proof obligation, not an assumed wall axiom. Finite depth is asked for the
occupied wall slots only (an empty slot has depth infinity).
from: P6.1, L6.5, L6.8, L6.9; X-Jordan. -/
def L6_10_shields : Prop := ForComparisons fun d J roots K U =>
  ∀ z ∈ K, CommonInternalAt d J roots U z ∨
    ∃ V B shields, ShieldAt d J roots U z V B shields ∧
      ∀ H ∈ shields, ∀ s i, (comparisonWalls (J s) i).isSome →
        d (comparisonWalls (J s)) (roots s) i < ⊤

/-- E6.4, pp. 99–101. Every constructed shield computes full graph depth
by the minimum of its entry depth plus actual local wall distance; at least
one term is finite. Quantifies over all protected occurrences simultaneously.
from: L6.10-shields (the G1 portion of L6.10), shortest-route concatenation.
The display is extracted inside L6.10, avoiding the map's apparent cycle. -/
def E6_4 : Prop := ForComparisons fun d J roots K U =>
  ∀ z ∈ K, ∀ V B shields, ShieldAt d J roots U z V B shields →
    ∀ H ∈ shields, ∀ s, DepthFormula (comparisonWalls (J s))
      (d (comparisonWalls (J s)) (roots s)) (H.at s)

/-- L6.10-relative, p. 100. One finite set contains all shield difference
vectors and all protected arrays after subtracting one even origin per side.
No bound on absolute exterior depth is asserted. from: E6.4, L6.10-shields. -/
def L6_10_relative : Prop := ForComparisons fun d J roots K U =>
  ∀ z ∈ K, ∀ V B shields, ShieldAt d J roots U z V B shields →
    ∀ H ∈ shields, RelativeArrays d J roots H

/-- P6.11, p. 101. All crossing callers performing a local operation have
one finite list of exact restricted shapes, layers, groupings and relative
depths, after shrinking the observation buffer. Entire internal hierarchies
remain common. from: L6.10, E6.4, D6.caller, L6.8, S10.P6_1_local (the same local
wall arcs in all copies, p. 100: "the restricted graph is also common"); X-Jordan. -/
def P6_11 : Prop :=
  ForComparisons (fun d J roots K U =>
    FiniteCallerPatterns d J roots K U ∧
    ∀ z ∈ K, CommonInternalAt d J roots U z ∨
      ∃ V B shields, ShieldAt d J roots U z V B shields)

/-- P6.11-crossing, p. 101. Finite alternatives are chosen jointly over
copies and callers, before any source seed is allocated. Thin passages use
the boundary-passage / interior-ball dichotomy. from: L6.10, E6.4, L6.8, S10.P6_1_local. -/
def P6_11_crossing : Prop := ForComparisons FiniteCallerPatterns

/-- U6.localVersions-geometry, pp. 101–102. Local field data measurably select
one finite list containing all eligible restricted caller keys, with a
measurable smaller buffer and chart-relative origins. This finite support
claim is for canonical geometry before source coupling. from: L6.10, P6.11. -/
def U6_localVersions_geometry : Prop :=
  ∀ d : DepthReader, IsGraphDepth d → ∀ (K : Set ℂ) (U : Window) (p q : Sph),
    Buffered K U p q →
    ∃ V : S10.LocalAuxiliaryField U → Window,
      Measurable V ∧
    ∃ patterns : S10.LocalAuxiliaryField U → List CellPattern,
      Measurable patterns ∧
    ∀ κ : Kernel (S10.LocalAuxiliaryField U) ExtensionArray,
      ConditionalMarginals U κ →
      ∀ᵐ x ∂S10.auxiliaryLaw.map (S10.localField U),
        K ⊆ points (V x) ∧ closure (points (V x)) ⊆ points U ∧
        ∀ᵐ J ∂κ x, ∀ roots : ℕ → ℕ,
          (∀ s, RingSeparates (J s) (roots s) p q) →
          ∃ origins : ℕ → DepthOrigins, ValidDepthOrigins K U origins ∧
            ∀ s C, CanonicalCaller d (J s) (roots s) C →
              CrossingCaller C (points (V x)) (points U) →
              restrictCaller C (V x) (origins s) ∈ patterns x

end CriticalFK.S11
