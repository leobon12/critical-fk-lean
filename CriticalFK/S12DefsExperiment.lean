import CriticalFK.S12DefsObservations
import CriticalFK.S12DefsMosaics
import CriticalFK.S11DefsPools
import CriticalFK.S11DefsPortions
import CriticalFK.S09DefsComparison
import Mathlib.Probability.Kernel.CondDistrib

/-! Data-only interfaces to the owners' coupled experiments. These are NOT
classes with assumed theorem fields. The propositions in S12Statements assert
the properties of the supplied actual experiment. Parameters keep the missing
all-target adapter visible instead of declaring a second law for it. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace CriticalFK.S12

structure PrimaryExperiment (Ω X : Type*) [MeasurableSpace Ω] where
  law : Measure Ω
  tree : Ω → PrimaryInput
  /-- A finite priority permutation, followed by the fixed countable exhaustion. -/
  scheduledTree : List Address → Ω → PrimaryInput
  finiteTree : ℕ → Ω → PrimaryInput
  perimeterScale : ℕ → ℝ
  triangleUnit : ℕ → ℝ
  target : Ω → Address → ℕ → ℝ
  ordinary : Ω → Address → Set ℝ
  /-- All-target prefixes, linearly normalized to unit time. -/
  route : Ω → Address → ℝ → ℝ≥0 → SidePath
  birth : Ω → Address → ℕ
  perimeter : Ω → Address → ℝ
  positive : Ω → Address → Bool
  inherited : Ω → Address → Option (S11.TargetInterval ℝ)
  source : Ω → Address → Option ℝ
  pool : Ω → ℕ → ℝ
  birthPast : Address → MeasurableSpace Ω
  area : Ω → Address → ℝ≥0∞
  triangles : ℕ → Ω → Address → ℕ
  cell : Ω → Address → Set X
  remaining : Ω → Finset Address → Set Address
  /-- Finite routes and their common-prefix observations are all read jointly. -/
  finiteRead : ℕ → Ω → ℕ → ℝ
  limitRead : Ω → ℕ → ℝ
  /-- Compact-survival restrictions indexed before the limit. -/
  survival : ℕ → Set Ω
  cylinderAddress : (k : ℕ) → Fin (k + 1) → Address
  cylinderHorizon : (k : ℕ) → Fin (k + 1) → ℝ≥0

def FreshBirth {Ω X} [MeasurableSpace Ω] (e : PrimaryExperiment Ω X)
    (ω : Ω) (a : Address) : Prop :=
  a = [] ∨ e.positive ω a = true ∨
    S11.inheritedTargets id (e.inherited ω a) = ∅

/-- Volume label in the paper's sphere normalization is triangle count/(2n).
The caller supplies the equivalent disk unit at other perimeter scales. -/
def scaledTriangleArea {Ω X} [MeasurableSpace Ω] (e : PrimaryExperiment Ω X)
    (n : ℕ) (ω : Ω) (a : Address) : ℝ≥0∞ :=
  ENNReal.ofReal (e.triangleUnit n * e.triangles n ω a)

def JointCodeConvergence {Ω X} [MeasurableSpace Ω] (e : PrimaryExperiment Ω X) : Prop :=
  ∀ k, WeakLimit
    (fun n => (e.law.restrict (e.survival k)).map (fun ω =>
      (e.finiteTree n ω, fun a => scaledTriangleArea e n ω a, e.finiteRead n ω)))
    ((e.law.restrict (e.survival k)).map (fun ω =>
      (e.tree ω, e.area ω, e.limitRead ω)))

/-- Borel recovery of every additional ordinary preterminal prefix; a single
reader works simultaneously for all continuously sampled target densities. -/
def OrdinaryRecovery {Ω X} [MeasurableSpace Ω] (e : PrimaryExperiment Ω X) : Prop :=
  ∃ read : PrimaryInput → Address → ℝ → ℝ≥0 → SidePath,
    Measurable (fun x : ((PrimaryInput × Address) × ℝ) × ℝ≥0 =>
      read x.1.1.1 x.1.1.2 x.1.2 x.2) ∧
    ∀ᵐ ω ∂e.law, ∀ a u, u ∈ e.ordinary ω a →
      ∀ t, read (e.tree ω) a u t = e.route ω a u t

/-- The conditional product construction changes the realization/readout
coupling; it preserves exactly its two specified marginals. -/
def conditionalRealization {T R E : Type*} [MeasurableSpace T]
    [MeasurableSpace R] [MeasurableSpace E]
    (μ : Measure (T × R)) (κ : Kernel T E) : Measure ((T × R) × E) :=
  μ ⊗ₘ (κ.comap Prod.fst measurable_fst)

/-- Rectangle identity is conditional independence, stated without selecting
versions on null conditioning fibers. -/
def ConditionalProductIdentity {T R E : Type*} [MeasurableSpace T]
    [MeasurableSpace R] [MeasurableSpace E]
    (μ : Measure (T × R)) (κ : Kernel T E) (ρ : Measure ((T × R) × E)) : Prop :=
  ∀ A B C, MeasurableSet A → MeasurableSet B → MeasurableSet C →
    ρ ((A ×ˢ B) ×ˢ C) = ∫⁻ tr in A ×ˢ B, κ tr.1 C ∂μ

example {T R E : Type*} [MeasurableSpace T] [MeasurableSpace R]
    [MeasurableSpace E] (κ : Kernel T E) :
    conditionalRealization (0 : Measure (T × R)) κ = 0 := by
  simp [conditionalRealization]
example {Ω X} [MeasurableSpace Ω] (e : PrimaryExperiment Ω X) (ω : Ω) :
    FreshBirth e ω [] := Or.inl rfl

end CriticalFK.S12
