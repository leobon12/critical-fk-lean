import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Connected.PathConnected

/-!
# Lemma 5.15: the spaces and the uniform hypotheses

The target may carry any compatible metric on a topological two-sphere. In particular it may
carry the paper's spherical distance. No metric, triangulation, or orientation is imposed on
the source spheres. Quantified bounds avoid a supremum of an empty or unbounded set.
-/

namespace CriticalFK.F06

open Set Metric

/-- The usual topological two-sphere. Its inherited distance is chordal. -/
abbrev Sphere := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- A sphere, with no chosen orientation. -/
def IsTopSphere (X : Type*) [TopologicalSpace X] : Prop := Nonempty (X ≃ₜ Sphere)

variable {X : ℕ → Type*} [∀ n, TopologicalSpace (X n)]
variable {Y : Type*} [MetricSpace Y]

/-- The images are eventually an `ε`-net for every positive `ε`. -/
def DenseImages (G : ∀ n, X n → Y) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ z : Y, ∃ x : X n, dist (G n x) z < ε

/-- Equation (5.2), including its uniformity in both lifts and in the index. -/
def UniformLifts (G : ∀ n, X n → Y) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x y : X n,
    dist (G n x) (G n y) < δ →
      ∃ p : Path x y, ∀ t, dist (G n (p t)) (G n x) < ε

/-- Uniform distance tends to zero, with the domains allowed to vary. -/
def UniformlyNear (F G : ∀ n, X n → Y) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x : X n, dist (F n x) (G n x) < ε

/-- Equation (5.3), tested along every sequence of indices tending to infinity. -/
def SequentialLifts (G : ∀ n, X n → Y) : Prop :=
  ∀ (r : ℕ → ℕ), Filter.Tendsto r Filter.atTop Filter.atTop →
    ∀ (x y : ∀ j, X (r j)) (z : Y),
      Filter.Tendsto (fun j => G (r j) (x j)) Filter.atTop (nhds z) →
      Filter.Tendsto (fun j => G (r j) (y j)) Filter.atTop (nhds z) →
      ∀ ε > 0, ∃ J : ℕ, ∀ j ≥ J,
        ∃ p : Path (x j) (y j), ∀ t, dist (G (r j) (p t)) z < ε

end CriticalFK.F06
