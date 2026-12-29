import CriticalFK.S14DefsProfiles
import CriticalFK.S14StatementsTopology
import Mathlib.Probability.Independence.Basic

noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace CriticalFK.S14

/-- Measurable coding obligation, pp.134–135 and R14 framework. A countable
product of probability-MEASURE VALUES on standard Borel spaces is standard
Borel, and evaluation of a vector of Markov kernels is measurable.
from: standard-Borel probability-measure coding, E7_1, E7_2. -/
def KernelVectorBorel : Prop :=
  ∀ (A : Type) [Countable A] (V : A → Type)
    [∀ a, MeasurableSpace (V a)] [∀ a, StandardBorelSpace (V a)],
    StandardBorelSpace (KernelVector A V) ∧
    ∀ (X : Type) [MeasurableSpace X] (k : (a : A) → Kernel X (V a))
      [∀ a, IsMarkovKernel (k a)], Measurable (kernelVector k)

/-- Conditional iid support bridge, p.135. Library marks may be correlated
across copies, but the marginal sequence must remain iid GIVEN L alone.
Finite range may depend on an additional random library and has no fixed bound.
from: T7_24a; conditional disintegration. -/
def ConditionalIIDSupport : Prop :=
  ∀ (L Y : Type) [MeasurableSpace L] [MeasurableSpace Y]
    [StandardBorelSpace Y] (μ : Measure L) [IsProbabilityMeasure μ]
    (R : Kernel L (ℕ → Y)) [IsMarkovKernel R]
    (ν : Kernel L Y) [IsMarkovKernel ν],
    (∀ᵐ l ∂μ, iIndepFun (fun n (z : ℕ → Y) => z n) (R l)) →
    (∀ᵐ l ∂μ, ∀ n, (R l).map (fun z => z n) = ν l) →
    (∀ᵐ p ∂(μ ⊗ₘ R), (range p.2).Finite) →
    ∀ᵐ l ∂μ, FiniteSupport (ν l)

/-- Measurable atom enumeration for general kernels, p.135. This is a theorem
to prove, not a field silently attached to finite support. -/
def MeasurableFiniteAtoms : Prop :=
  ∀ (L Y : Type) [MeasurableSpace L] [StandardBorelSpace L]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    (μ : Measure L) [IsProbabilityMeasure μ] (ν : Kernel L Y) [IsMarkovKernel ν],
    (∀ᵐ l ∂μ, FiniteSupport (ν l)) →
    ∃ c : AtomCatalogue L Y, c.IsMeasurable ∧
      Measurable (fun p : L × Y => c.tag p.1 p.2) ∧
      (∀ᵐ l ∂μ, c.ValidAt l ∧ c.law l = ν l) ∧
      (∀ᵐ p ∂(μ ⊗ₘ ν), c.tag p.1 p.2 < c.count p.1 ∧
        c.value p.1 (c.tag p.1 p.2) = p.2)

variable {X L A : Type} {V : A → Type}
  [MeasurableSpace X] [MeasurableSpace L] [Countable A]
  [∀ a, MeasurableSpace (V a)] [∀ a, StandardBorelSpace (V a)]
  [∀ a, Nonempty (V a)]

/-- Support clause of T7.24, pp.134–135. The entire vector, not each coordinate
separately, has finite conditional support given actual local heights/J/pools.
The experiment is the fixed common extraction; no extra chart library is present.
from: E7_1, E7_2, P7_9, L7_12, L7_18, L7_20, L7_21, L7_22, P7_23,
T7_24a, KernelVectorBorel, ConditionalIIDSupport. -/
def T7_24_support (D : ProfileExperiment X L A V) : Prop :=
  IsProbabilityMeasure D.joint ∧ StandardBorelSpace L ∧ Measurable D.localData ∧
  D.fullInputSigma ≤ ‹MeasurableSpace X› ∧ Measurable[D.fullInputSigma] D.vector ∧
  Measurable D.vector ∧ StandardBorelSpace (KernelVector A V) ∧
  D.inputLaw.map (fun x => (D.localData x, D.vector x)) =
    D.localLaw ⊗ₘ D.conditionalVector ∧
  ∀ᵐ l ∂D.localLaw, FiniteSupport (D.conditionalVector l)

/-- Tag clause of T7.24, p.135. The same finite conditional atom index realizes
every label at once, with actual conditional weights and no library dependence.
from: T7_24_support, MeasurableFiniteAtoms. -/
def T7_24_tag (D : ProfileExperiment X L A V) : Prop :=
  ∃ c : AtomCatalogue L (KernelVector A V), c.IsMeasurable ∧
    Measurable (fun x => c.tag (D.localData x) (D.vector x)) ∧
    (∀ᵐ l ∂D.localLaw, c.ValidAt l ∧ c.law l = D.conditionalVector l) ∧
    (∀ᵐ x ∂D.inputLaw,
      c.tag (D.localData x) (D.vector x) < c.count (D.localData x) ∧
      ∀ a, D.vector x a =
        c.value (D.localData x) (c.tag (D.localData x) (D.vector x)) a) ∧
    (∀ (s : Set L), MeasurableSet s → ∀ j, D.inputLaw.map (fun x =>
        (D.localData x, c.tag (D.localData x) (D.vector x)))
        (s ×ˢ {j}) = ∫⁻ l in s, c.weight l j ∂D.localLaw)

/-- T7.24, pp.134–135. One finite alternative for a fixed countable family of
common extractions/unit conversions, including a measurable common atom index.
from: E7_1, E7_2, P7_9, L7_12, L7_18, L7_20, L7_21, L7_22, P7_23, T7_24a. -/
def T7_24 (D : ProfileExperiment X L A V) : Prop :=
  T7_24_support D ∧ T7_24_tag D

end CriticalFK.S14
