import CriticalFK.S13DefsReference
import CriticalFK.S08DefsLaws
import CriticalFK.S12DefsCoordinates

/-! Concrete first-stage counts and words, using the owner raw-move law and
true S03 disk weights. The still owner-supplied data are the conditional step
decorations and the S12 exact local fiber/terminal-degree readouts. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Classical
namespace CriticalFK.S13

/-- One permanently fixed positive one-sided Gaussian density for counts. -/
def positiveCountMass (scale : ℝ) (n : ℕ) : ℝ≥0∞ :=
  if n = 0 then 0 else ENNReal.ofReal (Real.exp (-((n : ℝ) / scale - 1) ^ 2 / 2))

/-- Words keep their exact lengths and true conditional decorations. This is
sampling data, not a second definition of an exploration or a finite map. -/
abbrev RawReferenceStage (Decoration : Type) (sweeps chunks : ℕ) :=
  (Σ lengths : Fin sweeps → ℕ, ∀ i, Fin (lengths i) → S08.RawMove × Decoration) ×
  (Σ outer : Fin chunks → ℕ, Fin chunks → List ℕ)

def rawReferenceMass {Decoration : Type} {sweeps chunks : ℕ}
    (decorationMass : S08.RawMove → Decoration → ℝ≥0∞) (P : ℝ)
    (a : RawReferenceStage Decoration sweeps chunks) : ℝ≥0∞ :=
  (∏ i, positiveCountMass (F05.peelingTime P) (a.1.1 i) *
    ∏ k, ENNReal.ofReal (S08.moveWeight S03.cStar S03.f S03.gTilde (a.1.2 i k).1) *
      decorationMass (a.1.2 i k).1 (a.1.2 i k).2) *
  ∏ j, positiveCountMass P (a.2.1 j) * chunkMass (a.2.1 j) (a.2.2 j)

/-- A degree tag is retained so fillings at different boundary sizes do not
share a carrier by an implicit quotient or boundary identification. -/
abbrev TaggedDisk := Σ p : ℕ, S03.Disk p

def terminalAtomMass (degree : Option ℕ) (D : TaggedDisk) : ℝ≥0∞ :=
  if degree = some D.1 then S03.diskWeight S03.X D.2 / S03.diskPartition D.1 S03.X
  else 0

/-- Full D7.14 recipe. The fiber argument is the EXACT S12 local image fiber,
including local discrepancy columns and residue class, after remote columns
have been absorbed integrally. No survival barrier is imposed on raw words.
Invalid terminal degrees give the explicit cemetery via normalizeOr. -/
def finiteReferenceRecipe {Decoration : Type} (sweeps chunks dim terminals : ℕ)
    (decorationMass : S08.RawMove → Decoration → ℝ≥0∞)
    (fiber : RawReferenceStage Decoration sweeps chunks → Set (Fin dim → ℤ))
    (terminalDegree : (Fin dim → ℤ) → Fin terminals → Option ℕ)
    (firstCemetery : RawReferenceStage Decoration sweeps chunks)
    (mean : Fin dim → ℝ) (σ : ℝ) :
    ReferenceRecipe (RawReferenceStage Decoration sweeps chunks)
      (Fin dim → ℤ) (Fin terminals → TaggedDisk) where
  firstMass := rawReferenceMass decorationMass
  completionMass := fun P a => fiberMass (fiber a) P σ mean
  terminalMass := fun o ds => ∏ j, terminalAtomMass (terminalDegree o j) (ds j)
  cemeteryFirst := firstCemetery
  cemeteryCompletion := 0
  cemeteryTerminal := fun _ => ⟨0, S03.pointDisk⟩

@[simp] theorem positiveCountMass_zero (scale : ℝ) : positiveCountMass scale 0 = 0 := by
  simp [positiveCountMass]

@[simp] theorem terminalAtomMass_invalid (D : TaggedDisk) : terminalAtomMass none D = 0 := by
  simp [terminalAtomMass]

example {Decoration : Type} (p : S08.RawMove → Decoration → ℝ≥0∞)
    (P : ℝ) (a : RawReferenceStage Decoration 0 0) : rawReferenceMass p P a = 1 := by
  simp [rawReferenceMass]

example {Decoration : Type} (p : S08.RawMove → Decoration → ℝ≥0∞)
    (F : RawReferenceStage Decoration 0 0 → Set (Fin 0 → ℤ))
    (degrees : (Fin 0 → ℤ) → Fin 0 → Option ℕ)
    (a : RawReferenceStage Decoration 0 0) (o : Fin 0 → ℤ) :
    (finiteReferenceRecipe 0 0 0 0 p F degrees a 0 1).terminalMass o
      (fun j => Fin.elim0 j) = 1 := by simp [finiteReferenceRecipe]

end CriticalFK.S13
