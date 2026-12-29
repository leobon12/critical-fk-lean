import CriticalFK.ST1Geometry
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

noncomputable section
open Set MeasureTheory Topology
open scoped ENNReal
namespace CriticalFK.ST1

/-- The three marks have their product Borel structure. Distinctness imposes no
extra probabilistic assumption: it has probability one (`ST4.FiniteMeasureFacts`). -/
abbrev MarkTriple {n : ℕ+} (σ : Rotation n) :=
  {x : Fin 3 → FlagSphere σ // Function.Injective x}

def targetMark : Fin 3 → Sphere := ![sphereZero, sphereOne, sphereInfinity]

def IsNormalized {n : ℕ+} (σ : Rotation n) (x : MarkTriple σ)
    (φ : FlagSphere σ → Sphere) : Prop :=
  IsConformalUniformization σ φ ∧ ∀ i, φ (x.val i) = targetMark i

/-! The facts about these objects are proved in other files: sphere, charts and
uniformization in `P266.finiteGeometryFacts`, area and marks in `P266.FiniteMeasureFacts_holds`. The conformal map
which sends the marks to 0, 1, ∞ is `ST4.uniformization`; it exists and is unique by `P266.uniformizationExists`. -/

def markProduct {n : ℕ+} (σ : Rotation n) : Measure (Fin 3 → FlagSphere σ) :=
  Measure.pi (fun _ : Fin 3 => area σ)

/-- Restriction to the full-measure locus of distinct triples. -/
def markMeasure {n : ℕ+} (σ : Rotation n) : Measure (MarkTriple σ) :=
  (markProduct σ).comap Subtype.val

abbrev AreaMeasure := ProbabilityMeasure Sphere
instance areaMeasureMeasurable : MeasurableSpace AreaMeasure := borel AreaMeasure
instance areaMeasureBorel : BorelSpace AreaMeasure := ⟨rfl⟩

end CriticalFK.ST1
