import CriticalFK.S12DefsObservations
import CriticalFK.S10DefsPalm
import CriticalFK.S15DefsFields
import CriticalFK.S16DefsReaders
import CriticalFK.S16DefsSamplers
import Mathlib.Probability.ProductMeasure

/-! A reader interface to the owner's TRUE S12 profile extraction. Ω and W
are supplied by that extraction. This record is raw data and has no theorem
fields. It does not define a second graph, field, profile array or field class. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S16

structure FieldKernelExperiment (Ω : Type*) [MeasurableSpace Ω] (W : ℕ → Type*) where
  law : Measure Ω
  realField : Ω → PlaneField
  imaginaryField : Ω → S10.AuxiliaryField
  array : Ω → S12.ObservationArray W
  /-- Grouping of one compatible countable array into protected tests. -/
  coordinate : ℕ → ℕ → ℕ
  protectedSet : ℕ → Set ℂ

namespace FieldKernelExperiment
variable {Ω : Type*} [MeasurableSpace Ω] {W : ℕ → Type*}

def fields (E : FieldKernelExperiment Ω W) (ω : Ω) : PlaneField × S10.AuxiliaryField :=
  (E.realField ω,E.imaginaryField ω)

def fieldLaw (E : FieldKernelExperiment Ω W) : Measure (PlaneField × S10.AuxiliaryField) :=
  E.law.map E.fields

def output (E : FieldKernelExperiment Ω W) (b : ℕ) (ω : Ω) : ℕ → ℝ≥0∞ × ℝ≥0∞ :=
  fun j => ((E.array ω).lowerProfile (E.coordinate b j),
    (E.array ω).upperProfile (E.coordinate b j))

/-- The conditional reader of the actual raw array; no arbitrary K is supplied.
Probability/finite-mass and measurability assertions are separate. -/
def kernel (E : FieldKernelExperiment Ω W) (b : ℕ) :
    Kernel (PlaneField × S10.AuxiliaryField) (ℕ → ℝ≥0∞ × ℝ≥0∞) :=
  if h : IsFiniteMeasure E.law then
    letI := h
    condDistrib (E.output b) E.fields E.law
  else 0
end FieldKernelExperiment

def localFields (U : Window) (F : PlaneField × S10.AuxiliaryField) : S15.LocalPair U :=
  (restrictField U F.1,S10.localField U F.2)

def changedFields (f : ℂ → ℝ) (F : PlaneField × S10.AuxiliaryField) :
    PlaneField × S10.AuxiliaryField := (F.1 + regular ⊤ f,F.2)

/-- The whole Jordan disk and its loop, not merely arc fragments, must be
inside the field patch. One positive clearance protects the test. -/
def WholeWallAround (F : PlaneField × S10.AuxiliaryField) (B : Set ℂ)
    (U : Window) (W : S10.Wall) (side : Bool) : Prop :=
  let D := W.side (if side then .left else .right)
  S10.Occurs (S10.walls false F.2) W ∧ W.Valid ∧ pole ∉ closure D ∧
    closure D ∪ W.loop.trace ⊆ pt '' points U ∧
    ∃ δ > (0 : ℝ), ∀ x ∈ B, pt '' Metric.closedBall x δ ⊆ D

def ConstantNear (B : Set ℂ) (f : ℂ → ℝ) (b : ℝ) : Prop :=
  ∃ V : Set ℂ, IsOpen V ∧ B ⊆ V ∧ ∀ x ∈ V, f x = b

/-- Independent product construction, retaining the full fields as a coordinate. -/
def productReadout {F Y : Type*} [MeasurableSpace F] [MeasurableSpace Y]
    (μ : Measure F) (K : ℕ → Kernel F Y) : Measure (F × (ℕ → Y)) :=
  μ.bind (fun f => (Measure.infinitePi (fun i => K i f)).map (fun z => (f,z)))

example (F : PlaneField × S10.AuxiliaryField) :
    (changedFields (fun _ => 0) F).2 = F.2 := rfl
example (B : Set ℂ) (b : ℝ) : ConstantNear B (fun _ => b) b :=
  ⟨univ,isOpen_univ,subset_univ _,fun _ _ => rfl⟩
example {F Y : Type*} [MeasurableSpace F] [MeasurableSpace Y]
    (K : ℕ → Kernel F Y) : productReadout (0 : Measure F) K = 0 := by
  simp [productReadout]
end CriticalFK.S16
