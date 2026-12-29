import Mathlib.InformationTheory.KullbackLeibler.ChainRule
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-! The lift and entropy, pp.181–182,188–189. All laws are `Measure`;
normalization, measurability and finiteness are separate propositions. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace CriticalFK.S20

abbrev entropy {X : Type*} [MeasurableSpace X] (Q P : Measure X) : ℝ≥0∞ :=
  InformationTheory.klDiv Q P

def conditioned {X : Type*} [MeasurableSpace X] (P : Measure X) (E : Set X) :
    Measure X := (P E)⁻¹ • P.restrict E

/-- Zero measure on the empty set. No nonexistent probability is selected. -/
def uniformOn {A : Type*} [MeasurableSpace A] (s : Finset A) : Measure A :=
  (s.card : ℝ≥0∞)⁻¹ • ∑ a ∈ s, Measure.dirac a

/-- Ordered addresses, sampled independently WITH replacement. -/
def tupleUniform {A : Type*} [MeasurableSpace A] (s : Finset A) (d : ℕ) :
    Measure (Fin d → A) :=
  Measure.pi (fun _ : Fin d => uniformOn s)

/-- The original source is conditioned first; auxiliaries already present in
it retain their original conditional kernels. -/
def badAddressLift {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    (P : Measure X) (E : Set X) (bad : X → Finset A) (d : ℕ) :
    Measure (X × (Fin d → A)) :=
  (conditioned P E).bind fun x =>
    (tupleUniform (bad x) d).map (fun a => (x, a))

def liftDensity {X A : Type*} [MeasurableSpace X]
    (P : Measure X) (E : Set X) (bad : X → Finset A) (d : ℕ)
    (z : X × (Fin d → A)) : ℝ≥0∞ := by
  classical
  exact if z.1 ∈ E ∧ ∀ i, z.2 i ∈ bad z.1
    then (P E * (bad z.1).card ^ d)⁻¹ else 0

def addressReference {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    (P : Measure X) (candidates : Finset A) (d : ℕ) : Measure (X × (Fin d → A)) :=
  P.prod (tupleUniform candidates d)

/-- A measurable event sequence, without renormalizing its regular subset. -/
def NullTransfer {X : Type*} [MeasurableSpace X]
    (Q P : ℕ → Measure X) : Prop :=
  ∀ A : ℕ → Set X, (∀ n, MeasurableSet (A n)) →
    Tendsto (fun n => P n (A n)) atTop (𝓝 0) →
    Tendsto (fun n => Q n (A n)) atTop (𝓝 0)

/-- One common auxiliary kernel, including phases, on both sides. -/
def extendLaw {X U : Type*} [MeasurableSpace X] [MeasurableSpace U]
    (P : Measure X) (K : Kernel X U) : Measure (X × U) := P ⊗ₘ K

def conditionalEntropy {Z U : Type*} [MeasurableSpace Z] [MeasurableSpace U]
    (QZ : Measure Z) (Q P : Kernel Z U) : ℝ≥0∞ :=
  ∫⁻ z, entropy (Q z) (P z) ∂QZ

/-- The whole newly queried vector is one `U`; this cost is paid once, not
once per each of the order-N indices. -/
def logKernelCost {Z U : Type*} [MeasurableSpace Z] [MeasurableSpace U]
    (QZ : Measure Z) (Q P K : Kernel Z U) : ℝ :=
  ∫ z, ∫ u, MeasureTheory.llr (P z) (K z) u ∂Q z ∂QZ

example {A : Type*} [MeasurableSpace A] : uniformOn (∅ : Finset A) = 0 := by
  simp [uniformOn]
example {X : Type*} [MeasurableSpace X] (P : Measure X) :
    conditioned P ∅ = 0 := by simp [conditioned]
example {X A : Type*} [MeasurableSpace X] (P : Measure X)
    (bad : X → Finset A) (d : ℕ) (z : X × (Fin d → A)) :
    liftDensity P ∅ bad d z = 0 := by simp [liftDensity]
example {X : Type*} [MeasurableSpace X] (P : ℕ → Measure X) :
    NullTransfer P P := fun _ _ h => h
example {X : Type*} [MeasurableSpace X] (P : Measure X) [SigmaFinite P] :
    entropy P P = 0 := InformationTheory.klDiv_self P

end CriticalFK.S20
