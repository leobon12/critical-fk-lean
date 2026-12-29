import LQGMetric.Metric.LengthSpace
import Mathlib.Topology.MetricSpace.Completion
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! Deterministic interfaces for C2.15 and P2.16. Lengths and internal
distances use the proved metric-geometry API, with empty infimum equal to ∞.
The surrounding condition is stated by path separation, so no simplicity
of the loop is assumed. -/
noncomputable section
open Set Filter Topology
open LQGMetric.MetricGeometry

namespace CriticalFK.P03

/-- Arbitrarily short loops separating `p` from the complement of any prescribed
neighborhood. This is the topological content of a nonzero-winding loop in a
coordinate disk. The loop itself avoids `p`. -/
def HasShortSeparatingLoops {X : Type*} [PseudoEMetricSpace X] (p : X) : Prop :=
  ∀ U ∈ 𝓝 p, ∀ ε : ℝ, 0 < ε →
    ∃ z : X, ∃ β : Path z z,
      range β ⊆ U \ {p} ∧ pathLength β < ENNReal.ofReal ε ∧
      ∀ x ∉ U, ∀ γ : Path x p, ∃ t, γ t ∈ range β

/-- The extra upper estimate needed at a missing point. Finite distance to
each individual surrounding loop does not imply this uniform estimate. -/
def ShrinkingDiameters {Y S : Type*} [MetricSpace Y] [TopologicalSpace S]
    (j : Y → S) : Prop :=
  ∀ p : S, ∀ ε : ℝ, 0 < ε → ∃ U ∈ 𝓝 p,
    ∀ x y : Y, j x ∈ U → j y ∈ U → dist x y < ε

/-- Positive exit costs exclude identification of two different ends. In the
paper both estimates follow from the compatible second regular chart. -/
def SeparatedEnds {Y S : Type*} [MetricSpace Y] [TopologicalSpace S]
    (j : Y → S) : Prop :=
  ∀ p q : S, p ≠ q → ∃ U ∈ 𝓝 p, ∃ V ∈ 𝓝 q, ∃ c : ℝ, 0 < c ∧
    ∀ x y : Y, j x ∈ U → j y ∈ V → c ≤ dist x y

/-- Countable distance entries, using the compact-open Borel sigma algebra on
the continuous functions. On a compact sphere this is the uniform topology. -/
def distanceEntries {S : Type*} [TopologicalSpace S] (a : ℕ → S)
    (d : C(S × S, ℝ)) : ℕ × ℕ → ℝ := fun ij => d (a ij.1, a ij.2)

end CriticalFK.P03
