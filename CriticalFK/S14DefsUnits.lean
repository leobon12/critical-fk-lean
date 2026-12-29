import CriticalFK.S14DefsFields
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! The common reference extraction in two fixed unit systems. Its raw law
and exact finite samplers are S13 objects; this record stores only the two
extracted joint laws and their chosen coordinate relabelings. -/
noncomputable section
open Set MeasureTheory
namespace CriticalFK.S14

structure UnitReferenceProblem (S V : Type) [MeasurableSpace S]
    [MeasurableSpace V] (d : ℕ) where
  perimeter : ℕ → ℝ
  newPerimeter : ℕ → ℝ
  ratio : ℝ
  law : Measure (S × V)
  newLaw : Measure (S × V)
  parameterRelabel : S ≃ᵐ S
  /-- Common or explicitly converted passage-cost units; independent of ratio. -/
  payloadRelabel : V ≃ᵐ V
  continuousParameters : S → (Fin d → ℝ)
  positiveDomain : Set (Fin d → ℝ)

def singletonUnitReference : UnitReferenceProblem Unit Unit 0 where
  perimeter := fun n => n + 2
  newPerimeter := fun n => n + 2
  ratio := 1
  law := Measure.dirac ((), ())
  newLaw := Measure.dirac ((), ())
  parameterRelabel := MeasurableEquiv.refl _
  payloadRelabel := MeasurableEquiv.refl _
  continuousParameters := fun _ _ => 0
  positiveDomain := univ

example : singletonUnitReference.law univ = 1 := by simp [singletonUnitReference]
end CriticalFK.S14
