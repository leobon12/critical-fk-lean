import MoT.TopDefs
import Mathlib.Analysis.Convex.Hull
import Mathlib.Topology.UniformSpace.UniformConvergence

/-! Deterministic interfaces for the topology used on pp. 57–60. -/
noncomputable section
open Set Filter Topology
namespace CriticalFK.P37

abbrev Sphere := MoT.Top.S2

/-- The entire fibre is a singleton, and the map is a homeomorphism in open
neighborhoods. No differentiability or orientation is required. -/
def SingletonRegularAt {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (x : X) : Prop :=
  f ⁻¹' {f x} = {x} ∧
  ∃ (U : Set X) (V : Set Y), IsOpen U ∧ IsOpen V ∧ x ∈ U ∧
    ∃ e : U ≃ₜ V, ∀ u, (e u).val = f u.val

/-- A folded hull after its injectivity has been established. Degenerate
convex compacta, including points and segments, are allowed. -/
def IsEmbeddedHull (K : Set Sphere) : Prop :=
  ∃ C : Set ℂ, C.Nonempty ∧ IsCompact C ∧ Convex ℝ C ∧
    ∃ e : C → Sphere, IsEmbedding e ∧ Set.range e = K

/-- Finite-large-piece formulation; it is independent of an enumeration. -/
def IsNullFamily {ι : Type*} (K : ι → Set Sphere) : Prop :=
  ∀ ε > 0, {i | ε ≤ Metric.diam (K i)}.Finite

/-- Closed arcs suffice for the dimension argument: every embedded circle
can be split into finitely many closed arcs before enumeration. -/
def IntervalFreeSection {E : Type*} (F : Set E) (a : ℝ → E) : Prop :=
  ∀ s t : ℝ, s ∈ Icc 0 1 → t ∈ Icc 0 1 → s < t →
    ¬ a '' Icc s t ⊆ F

/-- An embedded closed arc or circle, given by its parametrization. -/
def IsArcOrCircle {E : Type*} [TopologicalSpace E] (C : Set E) : Prop :=
  (∃ a : ℝ → E, ContinuousOn a (Icc 0 1) ∧ InjOn a (Icc 0 1) ∧
    a '' Icc 0 1 = C) ∨
  (∃ e : ℂ → E, ContinuousOn e (Metric.sphere 0 1) ∧
    InjOn e (Metric.sphere 0 1) ∧ e '' Metric.sphere 0 1 = C)

/-- No nondegenerate subarc of the carrier is contained in the section. -/
def HasNoSubarc {E : Type*} [TopologicalSpace E] (F C : Set E) : Prop :=
  ∀ a : ℝ → E, ContinuousOn a (Icc 0 1) → InjOn a (Icc 0 1) →
    a '' Icc 0 1 ⊆ C → IntervalFreeSection F a

/-- Paths of exactly `n` edges, with no hidden equivalence closure. -/
def RelationChain {X : Type*} (R : X → X → Prop) : ℕ → X → X → Prop
  | 0, x, y => x = y
  | n + 1, x, y => ∃ z, RelationChain R n x z ∧ R z y

end CriticalFK.P37
