import CriticalFK.S14DefsCylinder
import CriticalFK.S14DefsProfiles
import CriticalFK.S14DefsMatching

noncomputable section
open Set MeasureTheory ProbabilityTheory IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.S14

/-- Data for supported comparison of two actual common-extraction inputs.
No field equivalence, local row equality, supported matching or kernel equality
is a structure field. In particular the comparison must PROVE local lattice
transport after recomputing the rows in the new length coordinates. -/
structure FieldComparisonProblem (X L A Geometry Signature E : Type) (V : A → Type)
    [MeasurableSpace X] [MeasurableSpace L] [MeasurableSpace E]
    [MeasurableSpace Signature] [∀ a, MeasurableSpace (V a)]
    (B d r k : ℕ) (dim : Fin B → ℕ) where
  first : ProfileExperiment X L A V
  second : ProfileExperiment X L A V
  coupling : Measure (X × X)
  fields : X → FieldPair
  /-- Includes chosen separating loop, ends, phase and unclocked auxiliary data. -/
  geometry : X → Geometry
  neighborhood : Fin B → Window
  constant : Fin B → ℝ
  difference : X × X → ℂ → ℝ
  /-- Cost/readout conversion, fixed by the common extraction, separate from c. -/
  convert : (a : A) → V a → V a
  signature₀ : X → ℕ → Signature
  signature₁ : X → ℕ → Signature
  neutral₀ : Measure (X × ℕ)
  neutral₁ : Measure (X × ℕ)
  localRows₀ : X → ℕ → S12.LocalProjection d r B dim
  localRows₁ : X → ℕ → S12.LocalProjection d r B dim
  columns₀ : X → ℕ → Fin B → Fin k → Fin r
  columns₁ : X → ℕ → Fin B → Fin k → Fin r
  oldArc : X × X → ℕ → Measure E
  newArc : X × X → ℕ → Measure E
  arcPoint : X × X → ℕ → E → ℂ
  oldClock : X × X → ℕ → Measure ℝ
  newClock : X × X → ℕ → Measure ℝ
  /-- Some b precisely for whole retained segments in comparison neighborhood b. -/
  clockPatch : ℕ → Option (Fin B)

namespace FieldComparisonProblem
variable {X L A Geometry Signature E : Type} {V : A → Type}
  [MeasurableSpace X] [MeasurableSpace L] [MeasurableSpace E]
  [MeasurableSpace Signature] [∀ a, MeasurableSpace (V a)]
  [∀ a, StandardBorelSpace (V a)] [∀ a, Nonempty (V a)]
  {B d r k : ℕ} {dim : Fin B → ℕ}

/-- Exactly the hypotheses printed for a coupled typical supported comparison.
Actual local heights and all relevant common geometry are retained. -/
def SupportedInputs (D : FieldComparisonProblem X L A Geometry Signature E V B d r k dim) : Prop :=
  IsProbabilityMeasure D.coupling ∧ Measurable D.fields ∧
  D.coupling.map Prod.fst ≪ D.first.inputLaw ∧
  D.coupling.map Prod.snd ≪ D.second.inputLaw ∧
  D.first.inputLaw.map D.fields ≪ arbitraryPairFieldLaw ∧
  D.second.inputLaw.map D.fields ≪ arbitraryPairFieldLaw ∧
  (∀ a, Measurable (D.convert a)) ∧
  ∀ᵐ p ∂D.coupling,
    D.geometry p.1 = D.geometry p.2 ∧ (D.fields p.1).2 = (D.fields p.2).2 ∧
    AdmissibleWeyl (D.difference p) ∧
    (D.fields p.2).1 = exteriorWeyl (D.difference p) (D.fields p.1).1 ∧
    ∀ b, LocalConstantChange (D.neighborhood b) (D.constant b)
      (D.fields p.1).1 (D.fields p.2).1

end FieldComparisonProblem

/-- Local area-one transfer keeps arbitrary-area and unit-area FULL-input
profile experiments distinct, so the fixed-volume version cannot be replaced
by conditioning on the null event {area=1}. -/
structure AreaTransferProblem (X L A Marked : Type) (V : A → Type)
    [MeasurableSpace X] [MeasurableSpace L] [MeasurableSpace Marked]
    [∀ a, MeasurableSpace (V a)] where
  arbitrary : ProfileExperiment X L A V
  unit : ProfileExperiment X L A V
  fields : X → FieldPair
  slabLeft : ℝ
  slabRight : ℝ
  /-- Restoring area marks and the actual ST2 three-point normalization. -/
  areaMarks : Kernel X Marked
  markedLocal : Marked → L
  markedVector : Marked → KernelVector A V

end CriticalFK.S14
