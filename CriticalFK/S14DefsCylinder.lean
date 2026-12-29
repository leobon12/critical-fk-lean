import CriticalFK.S14DefsFields
import CriticalFK.S01DefsCylinder
import CriticalFK.S10DefsField
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Calculus.ContDiff.Defs

/-! Explicit supported field classes, using the sole S01 cylinder and S10
auxiliary-field definitions. The mixing densities are everywhere positive
standard Gaussian densities. Whole laws remain Measures until identified. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S14

def arbitraryCylinderLaw : Measure S01.CylinderField :=
  ((S01.shapeLaw.prod (gaussianReal 0 1)).prod (gaussianReal 0 1)).map
    (fun p => S01.translateCylinder p.2 (shift (S01.cylinderShape 0 p.1.1) p.1.2))

def unitCylinderLaw : Measure S01.CylinderField :=
  (S01.shapeLaw.prod (gaussianReal 0 1)).map S01.translatedCriticalField

abbrev FieldPair := S01.CylinderField × S10.AuxiliaryField

def arbitraryPairFieldLaw : Measure FieldPair := arbitraryCylinderLaw.prod S10.auxiliaryLaw
def unitPairFieldLaw : Measure FieldPair := unitCylinderLaw.prod S10.auxiliaryLaw

/-- Real restrictions retain additive constants; J retains its SINGLE phase. -/
def fieldRestriction (U : Window) (p : FieldPair) : Fld U × S10.LocalAuxiliaryField U :=
  (restrictField U p.1, S10.localField U p.2)

/-- Actual local real heights, the prescribed auxiliary phase, and the owner's
private-pool carrier. There is NO quotient of the real field by constants. -/
abbrev LocalMatchingData {B : ℕ} (U : Fin B → Window) (Pool : Type) :=
  ((b : Fin B) → Fld (U b) × S10.LocalAuxiliaryField (U b)) × Pool

def localMatchingData {B : ℕ} (U : Fin B → Window) {Pool : Type}
    (p : FieldPair × Pool) : LocalMatchingData U Pool :=
  (fun b => fieldRestriction (U b) p.1, p.2)

/-- A bounded smooth finite-energy perturbation. This includes constants and
globally smooth sphere changes as well as compactly supported cylinder changes.
Finite energy replaces the insufficient bare word 'bounded'. -/
def AdmissibleWeyl (f : ℂ → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) f ∧ (∃ M : ℝ, ∀ z, |f z| ≤ M) ∧
  Integrable (fun z : ℂ => ‖fderiv ℝ f z‖ ^ 2) volume

def LocalConstantChange (U : Window) (c : ℝ)
    (h h' : S01.CylinderField) : Prop :=
  restrictField U h' = shift (restrictField U h) c

def exteriorWeyl (f : ℂ → ℝ) (h : S01.CylinderField) : S01.CylinderField :=
  h + regular deletedPlane f

/-- Old and refreshed fields differ only off the specified slab. -/
def SlabAgreement (a b : ℝ) (h h' : S01.CylinderField) : Prop :=
  restrictField (S01.slabWindow a b) h = restrictField (S01.slabWindow a b) h'

example (U : Window) (p : FieldPair) : (fieldRestriction U p).1 = restrictField U p.1 := rfl
example (a b : ℝ) (h : S01.CylinderField) : SlabAgreement a b h h := rfl
example (U : Window) (h : S01.CylinderField) : LocalConstantChange U 0 h h := by
  simp [LocalConstantChange, shift, IGBlueprint.Lib.N25_2.regular_zero]

theorem admissibleWeyl_constant (c : ℝ) : AdmissibleWeyl (fun _ => c) := by
  refine ⟨contDiff_const, ⟨|c|, fun _ => le_rfl⟩, ?_⟩
  simp

end CriticalFK.S14
