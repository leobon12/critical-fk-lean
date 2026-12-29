import CriticalFK.S15DefsPrototype
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.S15

/-- Independent increments with variance T, not standard deviation T. -/
def walkLaw (T : ℝ≥0) : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ => gaussianReal 0 T)

def walk (x : ℝ) (ω : ℕ → ℝ) (j : ℕ) : ℝ := x + ∑ k ∈ Finset.range j, ω k

def criticalTilt {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (H : ℕ → Ω → ℝ) (variance : ℕ → ℝ) (k : ℕ) : Measure Ω :=
  P.withDensity (fun ω => ENNReal.ofReal (Real.exp (2 * H k ω - 2 * variance k)))

def stoppedAt (X : ℕ → ℝ) (j₀ k : ℕ) (b : ℝ) : Prop :=
  j₀ ≤ k ∧ b ≤ X k ∧ ∀ j, j₀ ≤ j → j < k → X j < b

def lastIncrement (X : ℕ → ℝ) (j : ℕ) : ℝ := X j - X (j - 1)

def boundedLeaders (X : ℕ → ℝ) (j₀ : ℕ) (d U : ℝ) (G : Finset ℤ) : Finset ℕ :=
  (clumpLeaders X j₀ d G).filter (fun j => |lastIncrement X j| ≤ U)

def regressionTail (m : ℝ) (X : ℕ → ℝ) (j k : ℕ) : ℝ :=
  1 + |lastIncrement X j| +
    ∑ l ∈ Finset.Icc (j + 1) k, m ^ (-(l - j - 1 : ℤ)) * |lastIncrement X l|

/-- Field/array sigma fields are actual sub-sigma fields, not just collections of
pointwise random variables. The countable intersection is completed per law. -/
def restrictionSigma {Ω F : Type*} [MeasurableSpace F] (restriction : Ω → F) :
    MeasurableSpace Ω := MeasurableSpace.comap restriction inferInstance

def germSigma {Ω : Type*} (localSigma : ℕ → MeasurableSpace Ω) : MeasurableSpace Ω :=
  ⨅ n, localSigma n

def TrivialSigma {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (m : MeasurableSpace Ω) : Prop :=
  ∀ A : Set Ω, MeasurableSet[m] A → P A = 0 ∨ P A = 1

def DeterministicReading {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (V : Set ℂ) (Y : Ω → ℂ → ℝ) : Prop :=
  ∃ y : ℂ → ℝ, Measurable y ∧
    ∀ᵐ p ∂P.prod (volume.restrict V), Y p.1 p.2 = y p.2

def IntrinsicGermReading {Ω : Type*} (localProfile : ℂ → ℕ → MeasurableSpace Ω)
    (Y : Ω → ℂ → ℝ) : Prop :=
  ∀ x n, @Measurable Ω ℝ (localProfile x n) inferInstance (fun ω => Y ω x)

@[simp] theorem walk_zero (x : ℝ) (ω : ℕ → ℝ) : walk x ω 0 = x := by simp [walk]
@[simp] theorem walkLaw_mass (T : ℝ≥0) : walkLaw T univ = 1 := by
  unfold walkLaw
  exact measure_univ
@[simp] theorem regressionTail_self (m : ℝ) (X : ℕ → ℝ) (j : ℕ) :
    regressionTail m X j j = 1 + |lastIncrement X j| := by simp [regressionTail]
example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (V : Set ℂ) :
    DeterministicReading P V (fun _ _ => 0) :=
  ⟨fun _ => 0, measurable_const, Filter.Eventually.of_forall (fun _ => rfl)⟩
end CriticalFK.S15
