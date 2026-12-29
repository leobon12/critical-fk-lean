import CriticalFK.S13DefsComparison

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace CriticalFK.S13

section Chart
variable {B : ℕ} {X Y S U I G : Type}
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace S]
  [MeasurableSpace U] [MeasurableSpace I] [MeasurableSpace G]
  [StandardBorelSpace U] [Nonempty U] [StandardBorelSpace G]

/-- L7.15, pp.121–123. A Borel actual-entry projection of the augmented payload
reconstructs the full measured tree/chart almost surely. The equality is in
the upstream tree code, including all descendant and ancestor volume labels.
from: P5.11, P5.16, P5.17, P6.7, D7.1, L7.2, D7.3, D7.14.
Repair: candidate total projector and reconstructor are explicit data; no
compactness of arbitrary hypothetical path arrays is assumed. -/
def L7_15 (D : ChartExperiment B X Y S U I G) : Prop :=
  (∀ b, Measurable (D.project b)) ∧ Measurable D.reconstruct ∧
  ∀ᵐ z ∂D.actual, D.treeChart z = D.reconstruct (D.observable z)

/-- U7.4-projection-sigma, pp.122–123,125. Reading the whole tree/chart recovers
exactly all axes, nuisance trees and actual local projections, and conversely.
from: L7.15, D7.1, P5.17.
Repair: equality of completed conditioning sigma algebras, not equality in law. -/
def U7_4_projection_sigma (D : ChartExperiment B X Y S U I G) : Prop :=
  Measurable D.read ∧
  (∀ᵐ z ∂D.actual, D.read (D.treeChart z) = D.observable z) ∧
  completedObservationSigma D.actual D.treeChart =
    completedObservationSigma D.actual D.observable

/-- U7.4-factorization, p.125. After the joint bounded-density limit, integration
of discrepancies, nuisance convergence and localization exhaustion, the actual
law BEFORE revealing local continuations is the reference coordinate product
over its actual shared-data marginal.
from: L7.16, U7.4-weighted, U7.4-nuisance, U7.4-data.
This extra proof-sized step exposes the precise input used by the F08 assembly. -/
def U7_4_factorization (D : ChartExperiment B X Y S U I G) : Prop :=
  D.actual = D.actual.fst ⊗ₘ D.prior

/-- T7.17, p.125. Each common extraction has the fixed parameterized reference
versions and their product is the conditional law given the ENTIRE tree/chart.
The `reference` laws in D come from that extraction, not from all subsequences
simultaneously. The payload may itself be a countable product.
from: L7.13, D7.14, L7.15, L7.16, U7.4-projection-sigma, U7.4-nuisance,
U7.4-factorization, U7.4-data. -/
def T7_17 (D : ChartExperiment B X Y S U I G) : Prop :=
  D.BorelData ∧ D.joint = D.joint.fst ⊗ₘ D.productKernel

/-- E7.2, p.125. Integral/cylinder form of the whole-tree product law.
Only each block's own (S_b,I_b,G_b) enters the reference factor; unused
hypothetical continuations stay in the payload rather than the condition.
from: T7.17; F08 posterior rectangle formula. -/
def E7_2 (D : ChartExperiment B X Y S U I G) : Prop :=
  ∀ A : Set Y, MeasurableSet A → ∀ V : Fin B → Set U,
  (∀ b, MeasurableSet (V b)) →
  D.joint (A ×ˢ Set.univ.pi V) =
    ∫⁻ y in A, D.productKernel y (Set.univ.pi V) ∂D.joint.fst

end Chart

/-- L7.15-volume, pp.122–123. No skeleton dust: volumes of fresh descendants
sum to every ancestor volume on ONE common probability-one set.
from: P5.17, L7.15 finite compatible projections; critical cutting law.
`children` enumerates disjoint fresh pieces; rediscoveries use a single birth key. -/
def L7_15_volume {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ancestor : Ω → ℕ → ℝ≥0∞) (children : Ω → ℕ → ℕ → ℝ≥0∞)
    (skeleton : Ω → ℕ → ℝ≥0∞) : Prop :=
  ∀ᵐ ω ∂P, ∀ a, (∑' k, children ω a k) = ancestor ω a ∧ skeleton ω a = 0

/-- L7.15-stabilization, pp.121–122. Every actual compatible finite strict test
stabilizes under the common coupling. Arbitrary conflicting hypothetical tests
are not asserted independent or identified with fresh disk laws.
from: P5.11, L7.2, canonical birth-key consistency, jump non-threshold property. -/
def L7_15_stabilization {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (actualStrict : Ω → ℕ → Prop) (finiteRead limitRead : ℕ → Ω → ℕ) : Prop :=
  ∀ᵐ ω ∂P, ∀ test, actualStrict ω test →
    ∀ᶠ n in Filter.atTop, finiteRead n ω = limitRead test ω

end CriticalFK.S13
