import CriticalFK.P555Plan
import CriticalFK.P54SampleLocal
import CriticalFK.P922Cylinder

/-! P922: local cylinder charts and the explicit gauge truncation. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P922

def radius (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

/-- The inverse affine chart maps the closed observation disk away from zero. -/
def chartSafe (x : ℂ) (n : ℕ) (g : I01.AffineGauge) : Prop :=
  g.1 ≠ 0 ∧ radius n < dist x g.2

/-- Also avoid the area mark at one in the normalized sphere chart. -/
def markedSafe (x : ℂ) (n : ℕ) (g : I01.AffineGauge) : Prop :=
  chartSafe x n g ∧ radius n < dist x (g.1 + g.2)

def truncatedSphere (x : ℂ) (n : ℕ) : Measure P555.FieldPair :=
  ((P555.spherePairReference.prod I01.affineGaugeLaw).restrict
    {p | markedSafe x n p.2}).map (fun p => P555.fieldGauge p.2 p.1)

/-- The atom includes the unit-area field; the Gaussian includes its height mixture. -/
def heightMix : Measure ℝ := Measure.dirac 0 + gaussianReal 0 1

abbrev ChartSample := (S14.FieldPair × I01.AffineGauge) × ℝ

/-- The charge simplifies to -2 log |z-b| after an affine gauge. The
auxiliary field here is already in the observation coordinates. Unsafe charts
are explicitly set to zero in the real coordinate. -/
def chartRead (x : ℂ) (n : ℕ) (p : ChartSample) :
    S15.LocalPair (S15.germWindow x n) :=
  (if chartSafe x n p.1.2 then
    MoT.S03F1.comp (S15.germWindow x n)
      (fun z => (z - p.1.2.2) / p.1.2.1) (shift p.1.1.1 p.2) -
        regular (S15.germWindow x n) (fun z => 2 * Real.log ‖z - p.1.2.2‖)
   else 0,
   S10.localField (S15.germWindow x n) p.1.1.2)

def cylinderLocal (ν : Measure S14.FieldPair) (x : ℂ) (n : ℕ) :
    Measure (S15.LocalPair (S15.germWindow x n)) :=
  (((ν.prod I01.affineGaugeLaw).prod heightMix).restrict
    {p | chartSafe x n p.1.2}).map (chartRead x n)

abbrev MarkedSample := ((S01.ShapeSample × ℂ) × S10.AuxiliaryField) × I01.AffineGauge

def markedRead (x : ℂ) (n : ℕ) (p : MarkedSample × ℝ) :
    S15.LocalPair (S15.germWindow x n) :=
  chartRead x n (((P54.normalizedSampleField p.1.1.1, p.1.1.2), p.1.2), p.2)

def markedLocal (x : ℂ) (n : ℕ) :
    Measure (S15.LocalPair (S15.germWindow x n)) :=
  ((((P54.planeSampleLaw.prod S10.auxiliaryLaw).prod I01.affineGaugeLaw).prod
    heightMix).restrict {p | markedSafe x n p.1.2}).map (markedRead x n)

end CriticalFK.P922
