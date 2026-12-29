import CriticalFK.S12DefsProjections
import CriticalFK.S12DefsExperiment

/-! Spatial and exact-incidence outputs of a chart. -/
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.S12

structure Retention (B : ℕ) (X : Type*) where
  pieces : ℕ → Set X
  star : ℕ → Set X
  assignment : ℕ → Option (Fin B)
  area : ℕ → ℝ≥0∞
  perimeter : ℕ → ℝ
  terminal : ℕ → Bool

def Retention.Complete {B X} (r : Retention B X) (b : PrivateBuffers B X) : Prop :=
  (∀ i j, ((r.pieces i ∪ r.star i) ∩ b.protection j).Nonempty →
    r.assignment i = some j) ∧
  ∀ i j, r.assignment i = some j → r.pieces i ∪ r.star i ⊆ b.buffer j

def Retention.Reservoir {B X} (r : Retention B X) (U : Set X) : Prop :=
  ∃ i, r.terminal i = true ∧ r.assignment i = none ∧
    r.pieces i ⊆ U ∧ 0 < r.perimeter i ∧ 0 < r.area i ∧ r.area i < ⊤

structure RetentionExperiment (Ω Marks X : Type*) [MeasurableSpace Ω]
    [MeasurableSpace Marks] (B : ℕ) where
  law : Measure Ω
  marks : Ω → ℕ → Measure Marks
  chart : Ω → ℕ → Marks → Mosaic
  retention : Ω → ℕ → Marks → Retention B X
  /-- Successful primitive validity/survival tests; these contain no costs. -/
  admissible : Ω → ℕ → Set Marks
  /-- Regions whose interiors have not been inspected by the finite test. -/
  unobserved : Ω → Set X

/-- Exact occurrence relations. `whole` is the actual map incidence relation;
`raw` contains internal piece incidences and `consumed` the reverse slot pairs. -/
structure IncidenceAssembly (Flag : Type*) where
  whole : Flag → Flag → Prop
  raw : Flag → Flag → Prop
  consumed : Flag → Flag → Prop
  retained : Set Flag
  inner : Set Flag

def IncidenceAssembly.generated {Flag} (a : IncidenceAssembly Flag) : Flag → Flag → Prop :=
  Relation.EqvGen (fun x y => a.raw x y ∨ a.consumed x y)

def IncidenceAssembly.local {Flag} (a : IncidenceAssembly Flag) : Flag → Flag → Prop :=
  Relation.EqvGen (fun x y => x ∈ a.retained ∧ y ∈ a.retained ∧
    (a.raw x y ∨ a.consumed x y))

def IncidenceAssembly.FullStars {Flag} (a : IncidenceAssembly Flag) : Prop :=
  ∀ x ∈ a.inner, ∀ y, a.whole x y → y ∈ a.retained

/-- Exact reconstruction is equality of relations on occurrences, including
loops, pinches and zero-perimeter pieces, not equality of macroscopic points. -/
def IncidenceAssembly.Exact {Flag} (a : IncidenceAssembly Flag) : Prop :=
  ∀ x y, a.whole x y ↔ a.generated x y

structure SweepComparison (d r : ℕ) where
  translation : IntegerRow d r
  strict : Bool
  rawMinimum : ℤ
  /-- preceding exact pass/fail instructions, already in the chosen lift -/
  preceding : ℤ → CriticalFK.F07.IntVec d → CriticalFK.F07.IntVec r → Prop
  reaches : ℤ → CriticalFK.F07.IntVec d → CriticalFK.F07.IntVec r → Prop

/-- Closed viable prefixes and every consumer retain their exact rows. -/
structure ViableCase (d r : ℕ) (X : Type*) where
  lo : ℝ
  hi : ℝ
  tests : List (ℝ × ℝ)
  sourcePoint : ℝ → X
  transportedPoint : ℝ → X
  threshold : ℝ → ℝ
  anchorRow : IntegerRow d r
  consumerRow : IntegerRow d r
  sourceArc : Set X
  consumerArc : Set X
  thresholdArc : Set X
  /-- Actual oriented quantum lengths of the three displayed arcs. -/
  sourceLength : ℝ
  consumerLength : ℝ
  thresholdLength : ℝ
  macroscopicY : Fin d → ℝ
  kept : Bool

def ViableCase.Local {d r X} (c : ViableCase d r X) (V : Set X) : Prop :=
  c.sourceArc ⊆ V ∧ c.consumerArc ⊆ V ∧ c.thresholdArc ⊆ V

def ViableCase.ArcAccounting {d r X} (c : ViableCase d r X) : Prop :=
  c.anchorRow.macroscopic c.macroscopicY = c.sourceLength - c.thresholdLength ∧
  c.consumerRow.macroscopic c.macroscopicY = c.sourceLength - c.consumerLength

example {F : Type*} (a : IncidenceAssembly F) (x : F) : a.generated x x :=
  Relation.EqvGen.refl x
example {B X} (r : Retention B X) (h : ∀ i, r.area i = 0) (U : Set X) :
    ¬ r.Reservoir U := by
  rintro ⟨i, _, _, _, _, hi, _⟩
  simpa [h i] using hi

end CriticalFK.S12
