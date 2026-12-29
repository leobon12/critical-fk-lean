import CriticalFK.S21DefsSchedule
import CriticalFK.S21StatementsGraph
import CriticalFK.S21StatementsWitness
import CriticalFK.S22DefsAddressFamily

noncomputable section
open scoped BigOperators ENNReal Topology Classical
open MeasureTheory ProbabilityTheory Filter
namespace CriticalFK.S21

/-- A covered regular singleton cannot have a near-link witness: the row
would leave its tight full-leaf block. Height discrepancies remain random.
from: L11.1, D11.2-Graph, D11.2-TimeNodes. -/
def SingletonAlternatives : Prop := ∀ (n m d : ℕ) (D : EqualityData n m)
    (o : WitnessObservation d) (s : Scales) (a : Fin d) (base : Fin n)
    (i j K h : ℕ) (C c α : ℝ) (tag : WitnessTag d) (q : ℤ),
    D.Valid s.J → 2 ≤ s.R → 0 < s.T →
    D.leaves.time base = o.base a → base ∈ D.bases →
    j ∈ assignedNat K h i →
    WitnessHolds o s (s.g * K) C c α a i (assignedNat K h i) tag q →
    (∀ u v, tag = .nearLink u v → ∃ e,
      (D.row e).source = base ∧ D.leaves.time (D.row e).target = q ∧ (D.row e).depth = i) →
    D.leaves.Regular (s.r j) s.R j (D.leaves.node (s.r j) base) →
    D.component (s.r j) j (D.leaves.node (s.r j) base) ∈ D.singletons (s.r j) j →
    2 * s.r j / (s.R : ℝ) ^ 4 < Real.exp (2 * (s.g * K)) * s.r i →
    tag = .singular ∨ (∃ b b', tag = .twoBits b b' ∧ b ≠ b') ∨
      ∃ b a', tag = .auxiliary b a'

/-- L11.5, pp.201–202: quantitative precision/coverage and actual necessary
tests, retaining leaf anchors in random inner cores. from: L11.1, L11.3,
L11.4, E11.5, E11.6, D11.2-Graph. No deterministic height continuity added. -/
def L11_5 : Prop := E11_8 ∧ E11_9 ∧ SelectedWalls ∧ SingletonAlternatives

/-- The fiberwise form of L11.7, expressed directly by ORIGINAL stopped-word
kernels and arbitrary fresh-history transitions. A fixed code fixes Ko,Ki;
placements are checked inside the integral. No conditional successful code.
from: L3.2, L10.4, U11.1-Separation, U11.1-Consumption, U11.1-Tags,
U11.3-MultipleRecords, U11.3-Thinning, U11.3-DepthPacking,
U11.3-OriginShell, U11.3-BackwardIntegration. -/
def AuxiliaryFiberBound : Prop := ∀ (lambda theta C c Mlog : ℝ),
  0 < lambda → lambda < 1 / 2 → 2 * lambda < theta → theta < 1 →
  0 < C → 0 < c → 1 ≤ Mlog →
  ∃ Cshell : ℝ, 0 ≤ Cshell ∧ ∃ R₀ : ℕ, 2 ≤ R₀ ∧ ∀ d R : ℕ, 0 < d → R₀ ≤ R →
  ∃ Cpath t₀ M A : ℝ, ∃ p₀ : ℕ,
    0 < Cpath ∧ 1 < t₀ ∧ 4 ≤ M ∧ 0 < A ∧ 0 < p₀ ∧
  ∀ (H : Type) [MeasurableSpace H] [Countable H] [DiscreteMeasurableSpace H]
    (n steps n₀ : ℕ) (e : AuxiliaryExperiment H n) (s : Scales)
    (Ko Ki : ℕ → ℕ) (L : ℝ),
    (∀ k, IsMarkovKernel (e.advance k)) → s.R = R →
    t₀ ≤ s.r (s.J + 1) → Real.log s.T ≤ Mlog * Real.log (s.r (s.J + 1)) →
    2 * s.T ≤ n → 0 ≤ L → steps ≤ (2 * d + 1) * n₀ →
    ∀ h, auxiliaryScheduleMass e s d p₀ Ko Ki C c L M A 0 steps h ≤
      auxiliaryBound lambda s.g Cpath Cshell n₀
        (∑ k ∈ Finset.range steps, (Ko k + Ki k))

/-- The same original-law bound against every nonnegative main-word weight.
The constants and thresholds have the same sequential quantifier order. -/
def AuxiliaryWeightedBound : Prop := ∀ (lambda theta C c Mlog : ℝ),
  0 < lambda → lambda < 1 / 2 → 2 * lambda < theta → theta < 1 →
  0 < C → 0 < c → 1 ≤ Mlog →
  ∃ Cshell : ℝ, 0 ≤ Cshell ∧ ∃ R₀ : ℕ, 2 ≤ R₀ ∧ ∀ d R : ℕ, 0 < d → R₀ ≤ R →
  ∃ Cpath t₀ M A : ℝ, ∃ p₀ : ℕ,
    0 < Cpath ∧ 1 < t₀ ∧ 4 ≤ M ∧ 0 < A ∧ 0 < p₀ ∧
  ∀ (H : Type) [MeasurableSpace H] [Countable H] [DiscreteMeasurableSpace H]
    (n steps n₀ : ℕ) (e : AuxiliaryExperiment H n) (s : Scales)
    (Ko Ki : ℕ → ℕ) (L : ℝ),
    (∀ k, IsMarkovKernel (e.advance k)) → s.R = R →
    t₀ ≤ s.r (s.J + 1) → Real.log s.T ≤ Mlog * Real.log (s.r (s.J + 1)) →
    2 * s.T ≤ n → 0 ≤ L → steps ≤ (2 * d + 1) * n₀ →
    ∀ (μ : Measure H) (W : H → ℝ≥0∞),
      (∫⁻ h, W h * auxiliaryScheduleMass e s d p₀ Ko Ki C c L M A 0 steps h ∂ μ) ≤
        auxiliaryBound lambda s.g Cpath Cshell n₀
          (∑ k ∈ Finset.range steps, (Ko k + Ki k)) * ∫⁻ h, W h ∂ μ

/-- L11.7, pp.203–204: repaired fixed-specification conditional auxiliary
gain, also in the weighted form needed for the joint main integral.
from: AuxiliaryFiberBound, AuxiliaryWeightedBound (dependencies above).
The schedule specializes to S19's disintegration; no lift conditioning occurs. -/
def L11_7 : Prop := AuxiliaryFiberBound ∧ AuxiliaryWeightedBound

/-- U11.3-TargetGain, p.202, deferred to (11.20): the full JOINT integral
cost for the designated enumeration F of retained code specifications.
from: L11.4, L11.5, L11.7, P11.10, L11.11, L11.12.
F is data supplied by the map-to-code reader, not a hypothesis asserting an
estimate. This predicate is not universally asserted for fake enumerations.
All exact representatives, bins and sharing partitions occur in F.mass. -/
def U11_3_TargetGain
    (F : ℕ → ℕ → ℝ → ℝ → ℝ → ℝ → S22.AddressFamily)
    (Cpath : ℕ → ℕ → ℝ) (Cshell : ℝ) : Prop :=
  ∀ lambda theta beta A a : ℝ, 0 < lambda → lambda < 1 / 2 →
    2 * lambda < theta → theta < beta → beta < 1 → 0 < A → 0 < a →
  ∃ Cnoise : ℝ, 0 < Cnoise ∧ ∀ d : ℕ, 0 < d →
  ∃ C : ℝ, 0 < C ∧ ∃ R₀ : ℕ, 64 ≤ R₀ ∧ ∀ R : ℕ, R₀ ≤ R →
    ∀ ε : ℝ, 0 < ε →
      let Q := F d R lambda theta beta ε
      ∃ η : ℕ → ℝ, UniformError η ∧ ∀ᶠ k in atTop, ∀ code ∈ Q.keep k,
        Q.mass lambda A a (Cpath d R) Cshell k code ≤
          ENNReal.ofReal (Real.exp (-Q.cost lambda k code +
            C * (ε + (R : ℝ)⁻¹) * ((Q.scales k).N + Q.V k code) +
            Cnoise * Q.V k code / Real.log R + η k * ((Q.scales k).N + Q.V k code)))

end CriticalFK.S21
