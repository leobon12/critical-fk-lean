import CriticalFK.S13DefsComparison

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace CriticalFK.S13

/-- U7.4-density-atoms, p.124. The exact occurrence-labelled mass ratio contains
EVERY listed factor and exact assembly constraint, before any observation map.
from: L3.2, E3.3, E5.1, L7.8, P7.9, L7.11, D7.14.
Repair G4: this is a proof obligation on the actual ledger, not an assertion
that a hypothetical legal assembly is automatically supported. -/
def U7_4_density_atoms {Ω : Type} [MeasurableSpace Ω] [Countable Ω]
    [MeasurableSingletonClass Ω] (D : DensityLedger Ω) : Prop :=
  (∀ ω, D.actualMass ω ≠ 0 → 0 < D.referenceMass ω ∧ D.referenceMass ω < ∞) ∧
  (∀ ω, D.actualMass ω = D.enumeratedWeight ω * D.referenceMass ω) ∧
  atomicLaw D.actualMass = (atomicLaw D.referenceMass).withDensity D.enumeratedWeight

section Comparison
variable {E S Z : Type} [TopologicalSpace E] [MeasurableSpace E]
  [MeasurableSpace S] [MeasurableSpace Z]

/-- U7.4-density, p.124. Actual localized chart measures are exactly weighted
UNLOCALIZED references. The density is retained jointly if it is not readable
from a reduced observation. from: U7.4-density-atoms; measurable pushforward. -/
def U7_4_density (D : DensityComparison E S Z) : Prop :=
  (∀ j, IsProbabilityMeasure (D.reference j)) ∧
  (∀ j, IsFiniteMeasure (D.actual j)) ∧
  ∀ m j, Measurable (D.cutoff m j) ∧ Measurable (D.weight m j) ∧
    D.localized m j = (D.reference j).withDensity
      (fun e => ENNReal.ofReal (D.weight m j e))

/-- U7.4-joint, p.124. Joint convergence of all payloads AND the bounded density
to a weight depending only on the chart macro data and nuisance discrepancies.
from: U7.4-density, U7.4-gaussian, L7.8, L5.10.
The bound depends on the fixed chart and localization; it is not uniform in m. -/
def U7_4_joint (D : DensityComparison E S Z) : Prop :=
  Measurable D.scales ∧ Measurable D.discrepancy ∧
  IsProbabilityMeasure D.referenceLimit ∧
  ∀ m, Measurable (D.limitWeight m) ∧ ∃ C : ℝ, 0 ≤ C ∧
    (∀ j e, 0 ≤ D.weight m j e ∧ D.weight m j e ≤ C) ∧
    (∀ e, 0 ≤ D.limitWeight m (D.scales e, D.discrepancy e) ∧
      D.limitWeight m (D.scales e, D.discrepancy e) ≤ C) ∧
    S03.WeakLimit
      (fun j => (D.reference j).map (fun e => (e, D.weight m j e)))
      (D.referenceLimit.map
        (fun e => (e, D.limitWeight m (D.scales e, D.discrepancy e))))

/-- U7.4-exhaustion, pp.124–125. Continuity localizations exhaust ACTUAL mass,
including a uniform-in-size tail. Pointwise tube convergence cannot replace it.
from: L7.8, L7.12, path tightness, geometric-run tails, exact chart mass.
Repair G12: an epsilon/eventually formulation avoids hidden interchange of limits. -/
def U7_4_exhaustion (D : DensityComparison E S Z) : Prop :=
  IsFiniteMeasure D.actualLimit ∧
  (∀ m j e, D.cutoff m j e ≤ 1) ∧ (∀ m e, D.limitCutoff m e ≤ 1) ∧
  (∀ m j e, D.cutoff m j e ≤ D.cutoff (m + 1) j e) ∧
  (∀ m e, D.limitCutoff m e ≤ D.limitCutoff (m + 1) e) ∧
  (∀ m, Measurable (D.limitCutoff m)) ∧
  (∀ ε : ℝ, 0 < ε → ∃ m, ∀ᶠ j in atTop,
    (∫⁻ e, 1 - D.cutoff m j e ∂D.actual j) ≤ ENNReal.ofReal ε) ∧
  (∀ ε : ℝ, 0 < ε → ∃ m,
    (∫⁻ e, 1 - D.limitCutoff m e ∂D.actualLimit) ≤ ENNReal.ofReal ε) ∧
  ∀ m, S03.WeakLimit (D.localized m) (D.localizedLimit m)

/-- L7.16, pp.123–125. Exact domination, bounded JOINT density convergence and
actual-mass exhaustion, on one common extraction and fixed chart type.
from: U7.4-density, U7.4-joint, U7.4-exhaustion, U7.4-weighted,
L7.8, L7.11, L7.12, D7.14. -/
def L7_16 (D : DensityComparison E S Z) : Prop :=
  U7_4_density D ∧ U7_4_joint D ∧ U7_4_exhaustion D

end Comparison

/-- U7.4-weighted, pp.124–125. Weak convergence INCLUDING a bounded weight
passes to weighted finite measures. This general lemma is not specific to FK.
from: X-WeakConvergence; bounded continuous tests on the product with [0,C]. -/
def U7_4_weighted : Prop :=
  ∀ (E : Type) [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    (R : ℕ → Measure E) (R₀ : Measure E) (w : ℕ → E → ℝ) (w₀ : E → ℝ)
    (C : ℝ), (∀ j, IsProbabilityMeasure (R j)) → IsProbabilityMeasure R₀ →
    (∀ j, Measurable (w j)) → Measurable w₀ → 0 ≤ C →
    (∀ j e, 0 ≤ w j e ∧ w j e ≤ C) → (∀ e, 0 ≤ w₀ e ∧ w₀ e ≤ C) →
    S03.WeakLimit (fun j => (R j).map (fun e => (e, w j e)))
      (R₀.map (fun e => (e, w₀ e))) →
    S03.WeakLimit (fun j => (R j).withDensity (fun e => ENNReal.ofReal (w j e)))
      (R₀.withDensity (fun e => ENNReal.ofReal (w₀ e)))

/-- U7.4-weighted-integrate, p.125. Integrating the nuisance discrepancy leaves
only the macro weight; Q may depend on S. The identity is unnormalized and
also valid for zero weight. from: Tonelli; X-StdBorel; U7.4-weighted. -/
def U7_4_weighted_integrate : Prop :=
  ∀ (S Z U : Type) [MeasurableSpace S] [MeasurableSpace Z] [MeasurableSpace U]
    (ρ : Measure S) [IsFiniteMeasure ρ]
    (Q : Kernel S Z) [IsMarkovKernel Q] (K : Kernel S U) [IsMarkovKernel K]
    (w : S × Z → ℝ≥0∞), Measurable w →
    ((ρ ⊗ₘ (Q ×ₖ K)).withDensity (fun z => w (z.1, z.2.1))).map
      (fun z => (z.1, z.2.2)) =
    (ρ.withDensity (fun s => ∫⁻ z, w (s, z) ∂Q s)) ⊗ₘ K

/-- U7.4-nuisance, pp.123,125. Every supported converging exact parameter
sequence, and EVERY compatible retained-payload sequence, has the same limiting
nuisance kernel, jointly including descendant volumes. This is stronger than
independence at finite sizes or marginal weak convergence.
from: E3.7, E5.1, P5.11, P5.17, L7.8, L7.15, U7.4-gaussian.
`valid` is exact support/strict incoming interval data supplied by the chart;
`scale` includes lengths, durations, endpoints, intervals and o(P) shifts. -/
def U7_4_nuisance {A S U N : Type}
    [MeasurableSpace S] [MeasurableSpace U] [MeasurableSpace N]
    [TopologicalSpace S] [TopologicalSpace N]
    (valid : ℕ → A → U → Prop) (scale : ℕ → A → S) (supported : Set S)
    (finiteLaw : ℕ → A → U → Measure N)
    (jointLimit : Measure ((S × U) × N)) : Prop :=
  ∃ Q : Kernel S N, IsMarkovKernel Q ∧
    (∀ (a : ℕ → A) (u : ℕ → U) (s : S), s ∈ supported →
      (∀ j, valid j (a j) (u j)) → Tendsto (fun j => scale j (a j)) atTop (𝓝 s) →
      S03.WeakLimit (fun j => finiteLaw j (a j) (u j)) (Q s)) ∧
    jointLimit = jointLimit.fst ⊗ₘ Q.comap Prod.fst measurable_fst

end CriticalFK.S13
