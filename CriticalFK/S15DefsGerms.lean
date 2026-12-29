import CriticalFK.S15DefsFields
import CriticalFK.S15DefsWalk
import CriticalFK.S12DefsObservations
import Mathlib.Probability.Kernel.CondDistrib

/-! Actual restriction and profile sigma algebras, pp.144–145. Inputs/readouts
remain the owner's objects; this file only defines the germs used in §8. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S15

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Completion by the ambient probability's null sets, on the uncompleted model. -/
def completedSigma (P : Measure Ω) (m : MeasurableSpace Ω) : MeasurableSpace Ω :=
  m ⊔ MeasurableSpace.generateFrom {A : Set Ω | P A = 0}

def germWindow (x : ℂ) (n : ℕ) : Window :=
  ⟨Metric.ball x (1 / ((n : ℝ) + 1)), Metric.isOpen_ball⟩

/-- Raw context. No independence, birth identity, tail triviality, or
measurability theorem is made a record field. These are statement conclusions. -/
structure GermData (Ω : Type*) [MeasurableSpace Ω] where
  law : Measure Ω
  fields : Ω → PlaneField × S10.AuxiliaryField
  profile : Ω → ℕ → ℝ≥0∞
  support : ℕ → Set ℂ
  rotate : ℂ → ℝ → Ω → Ω

def GermData.localFields (d : GermData Ω) (x : ℂ) (n : ℕ) (ω : Ω) :
    LocalPair (germWindow x n) :=
  (restrictField (germWindow x n) (d.fields ω).1,
    S10.localField (germWindow x n) (d.fields ω).2)

def GermData.fieldSigma (d : GermData Ω) : MeasurableSpace Ω := restrictionSigma d.fields

def GermData.localFieldSigma (d : GermData Ω) (x : ℂ) (n : ℕ) : MeasurableSpace Ω :=
  completedSigma d.law (restrictionSigma (d.localFields x n))

def GermData.fieldGerm (d : GermData Ω) (x : ℂ) : MeasurableSpace Ω :=
  germSigma (d.localFieldSigma x)

def GermData.localProfileSigma (d : GermData Ω) (x : ℂ) (n : ℕ) : MeasurableSpace Ω :=
  restrictionSigma (fun ω (q : {q // d.support q ⊆ points (germWindow x n)}) =>
    d.profile ω q.val)

def GermData.IsReading (d : GermData Ω) (V : Set ℂ) (Y : Ω → ℂ → ℝ) : Prop :=
  Measurable (Function.uncurry Y) ∧ (∃ M : ℝ, ∀ ω x, |Y ω x| ≤ M) ∧
  ∀ x ∈ V, ∀ n, @Measurable Ω ℝ (d.localProfileSigma x n) inferInstance (fun ω => Y ω x)

/-- Chosen kernels are data. Their joint-law identities and germ measurability
are conclusions, always for supported conditioning inputs. -/
def GermKernelConclusion (d : GermData Ω) (V : Set ℂ) (Y : Ω → ℂ → ℝ) : Prop :=
  ∃ K : ℂ → Kernel (PlaneField × S10.AuxiliaryField) ℝ,
    (∀ᵐ x ∂volume.restrict V,
      d.law.map (fun ω => (d.fields ω, Y ω x)) = (d.law.map d.fields) ⊗ₘ K x ∧
      ∀ A : Set ℝ, MeasurableSet A →
        @Measurable Ω ℝ≥0∞ (d.fieldGerm x) inferInstance (fun ω => K x (d.fields ω) A)) ∧
    (∀ᵐ p ∂(volume.restrict V).prod (volume.restrict V), p.1 ≠ p.2 →
      d.law.map (fun ω => (d.fields ω, (Y ω p.1, Y ω p.2))) =
        (d.law.map d.fields) ⊗ₘ (K p.1 ×ₖ K p.2))

def RotationNullTransport (d : GermData Ω) (Θ : Set ℝ) : Prop :=
  ∀ᵐ x ∂(volume : Measure ℂ), ∀ θ ∈ Θ, ∀ A : Set Ω, MeasurableSet A →
    (d.law A = 0 ↔ d.law ((d.rotate x θ) ⁻¹' A) = 0) ∧
    (d.law A = 1 ↔ d.law ((d.rotate x θ) ⁻¹' A) = 1)

example (P : Measure Ω) : (⊥ : MeasurableSpace Ω) ≤ completedSigma P ⊥ := bot_le
example (x : ℂ) : x ∈ points (germWindow x 0) := by
  norm_num [germWindow, IGBlueprint.points, Metric.mem_ball]
example (d : GermData Ω) (V : Set ℂ) : d.IsReading V (fun _ _ => 0) := by
  exact ⟨measurable_const, ⟨0, fun _ _ => by simp⟩, fun _ _ _ => measurable_const⟩
end CriticalFK.S15
