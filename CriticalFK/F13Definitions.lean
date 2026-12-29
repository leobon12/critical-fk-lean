import Mathlib.Topology.MetricSpace.GromovHausdorff
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! Definitions for the deterministic part of Corollary 1.3, paper pp. 5–6.
The ambient-space definition applies to finite measures, including zero mass.
The coupling criteria below concern probability measures, as in the paper.
The product metric used for graphs is Mathlib's maximum metric; it has the
same Hausdorff convergence as the paper's sum metric (bounded by three times it).
-/

open Set Filter Topology MeasureTheory Metric
open scoped ENNReal

namespace CriticalFK.F13

/-- The full embedded distance graph, with both endpoints retained. -/
def distanceGraph {V S : Type*} (i : V → S) (d : V → V → ℝ) : Set ((S × S) × ℝ) :=
  Set.range fun p : V × V => ((i p.1, i p.2), d p.1 p.2)

/-- A correspondence covers every point of both spaces, including points
outside the support of the measures. -/
def IsCorrespondence {X Y : Type*} (R : Set (X × Y)) : Prop :=
  (∀ x, ∃ y, (x, y) ∈ R) ∧ (∀ y, ∃ x, (x, y) ∈ R)

/-- Pointwise distortion bound; avoids a supremum over an empty set. -/
def DistortionLE {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (R : Set (X × Y)) (δ : ℝ) : Prop :=
  ∀ p ∈ R, ∀ q ∈ R, |dist p.1 q.1 - dist p.2 q.2| ≤ δ

/-- Closed correspondences and probability couplings at tolerance `ε`.
This is the usual `max(distortion/2, bad mass)` convention. -/
def CouplingWitness {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (ε : ℝ) : Prop :=
  ∃ R : Set (X × Y), IsClosed R ∧ IsCorrespondence R ∧ DistortionLE R (2 * ε) ∧
    ∃ π : Measure (X × Y), IsProbabilityMeasure π ∧
      π.map Prod.fst = μ ∧ π.map Prod.snd = ν ∧ π Rᶜ ≤ ENNReal.ofReal ε

/-- An admissible metric on the disjoint union. Infimizing over these gives
exactly the usual ambient-space definition (positive cross-distance is harmless
under an infimum). The measurable space in the ambient space is its Borel space. -/
structure Ambient (X Y : Type*) [MetricSpace X] [MetricSpace Y] where
  metric : MetricSpace (X ⊕ Y)
  left : @Isometry X (X ⊕ Y) _ metric.toPseudoEMetricSpace Sum.inl
  right : @Isometry Y (X ⊕ Y) _ metric.toPseudoEMetricSpace Sum.inr

noncomputable def Ambient.cost {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y]
    (a : Ambient X Y) (μ : Measure X) (ν : Measure Y) : ℝ≥0∞ :=
  letI := a.metric
  letI : TopologicalSpace (X ⊕ Y) := a.metric.toUniformSpace.toTopologicalSpace
  letI := borel (X ⊕ Y)
  max (hausdorffEDist (Set.range (Sum.inl : X → X ⊕ Y)) (Set.range Sum.inr))
    (levyProkhorovEDist (μ.map Sum.inl) (ν.map Sum.inr))

/-- Gromov–Hausdorff–Prokhorov extended distance, with the maximum convention. -/
noncomputable def ghpEDist {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y) : ℝ≥0∞ :=
  ⨅ a : Ambient X Y, a.cost μ ν

/-- Real-valued distance, for nonempty compact spaces and finite measures. -/
noncomputable def ghpDist {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y) : ℝ :=
  (ghpEDist μ ν).toReal

end CriticalFK.F13
