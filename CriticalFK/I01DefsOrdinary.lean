import CriticalFK.ST4Finite
import CriticalFK.I01DefsPrimaryLimit
import CriticalFK.I01DefsObservations
import CriticalFK.S09DefsMarked
import CriticalFK.S17DefsExtraction
import Mathlib.Probability.Distributions.Gaussian.Real

/-! The ordinary experiment retains separate finite maps at every integer
perimeter offset. The limiting marked surface is shared, and every path cost
is still the number of original primal edges. No comparison is a data field. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.I01

structure OrdinaryData (Ω : Type) [MeasurableSpace Ω] where
  law : Measure Ω
  index : ℕ → ℕ
  unit : ℕ → ℝ
  finite : ℤ → ℕ → Ω → PalmSample
  limit : Ω → S09.SphereMarked
  height : Ω → ℝ

namespace OrdinaryData
variable {Ω : Type} [MeasurableSpace Ω]

def perimeter (x : OrdinaryData Ω) (i : ℤ) (j : ℕ) : ℝ :=
  (2 : ℝ) ^ (((x.index j : ℤ) - i).toNat)

def state (x : OrdinaryData Ω) (ω : Ω) : ST2.State :=
  ST2.resampledState (x.limit ω).1.1.1 (x.limit ω).1.2

def field (x : OrdinaryData Ω) (ω : Ω) : PlaneField :=
  shift (ST2.localField 2 (x.state ω).1) (x.height ω)

def marked (x : OrdinaryData Ω) (i : ℤ) (j : ℕ) (ω : Ω) : S09.FiniteMarked :=
  let z := x.finite i j ω
  ⟨⟨ST4.size z.1, z.2.1.1⟩, ((markedLoop z).loop, false)⟩

/-- The placements witnessing geometric convergence also identify the actual
uniformized maps used by passage. A separate existential marked comparison
would allow unrelated graph-profile and field coordinates. -/
def NormalizedComparison (x : OrdinaryData Ω) (i : ℤ) (ω : Ω) : Prop :=
  ∃ H : ∀ j, S09.Source (x.marked i j ω).1 ≃ₜ ST1.Sphere,
    (∀ j, S09.PositivePlacement (x.marked i j ω).1 (H j)) ∧
    S09.placedFlagMesh (fun j => (x.marked i j ω).1) H ∧
    S09.FiniteWeakly (fun j => S09.placedArea (x.marked i j ω).1 (H j))
      ((x.limit ω).1.1.1.2 : Measure ST1.Sphere) ∧
    S09.FullLoopComparison (fun j => (x.marked i j ω).1) (x.limit ω).1 H ∧
    (∀ k : Fin 3, Tendsto (fun j => H j ((x.finite i j ω).2.1.1.2.val k))
      atTop (𝓝 ((x.limit ω).1.2 k))) ∧
    TendstoUniformly (fun j z =>
      ST4.uniformization (ST1.representative (x.finite i j ω).2.1.1.1).1
        (x.finite i j ω).2.1.1.2 ((H j).symm z))
      (S16.prescribedNormalization (x.limit ω).1.2) atTop

def passage (x : OrdinaryData Ω) (ξ : ℝ) (i : ℤ) :
    S17.PassageData Ω prototypeChart.1 (fun _ => WalkCode) where
  available ω j w := walkAvailable (x.finite i j ω).2.1 w prototypeChart
  draw ω j w := walkDraw (x.finite i j ω).2.1 w prototypeChart
  edges _ _ w := w.steps.length
  vertex ω j w := walkVertex (x.finite i j ω).2.1 w prototypeChart
  part _ := WalkCode.part
  reverse _ := WalkCode.reverse
  denominator j := x.unit j * S18.weight ξ i

def metric (x : OrdinaryData Ω) (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric)
    (ω : Ω) : P02.Distance prototypeChart.1 :=
  S02.localMetric ξ D prototypeChart.1 (restrictField prototypeChart.1 (x.field ω))

def comparison (x : OrdinaryData Ω) (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric) :=
  S18.comparisonOf x.law (x.passage ξ.val) (x.metric ξ D) ξ.val

def observations (x : OrdinaryData Ω) (ξ : ℝ) (i : ℤ) (ω : Ω) :
    S12.ObservationArray (fun _ => WalkCode) where
  test j q k := {w | w.Valid (x.finite i j ω).2.1 ∧
    (tests q k).Reads (walkPoint (x.finite i j ω).2.1 w)}
  cost j _ w := ENNReal.ofReal ((w.steps.length : ℝ) /
    (x.unit j * S18.weight ξ i))

def restrict (x : OrdinaryData Ω) (r : ℕ → ℕ) : OrdinaryData Ω where
  law := x.law
  index := x.index ∘ r
  unit := x.unit ∘ r
  finite i j := x.finite i (r j)
  limit := x.limit
  height := x.height

end OrdinaryData

/-- The continuum measure class is fixed by the actual critical sphere/CLE
Palm law, with the two original area ends separated by the selected loop.
A Gaussian height is only a positive reference density for Lebesgue class. -/
def OrdinaryEnds (z : S09.SphereMarked) : Prop :=
  z.2.2 = false ∧
    ((z.1.2 0 ∈ S08.sideDomain z.2.1 false ∧
      z.1.2 2 ∈ S08.sideDomain z.2.1 true) ∨
     (z.1.2 0 ∈ S08.sideDomain z.2.1 true ∧
      z.1.2 2 ∈ S08.sideDomain z.2.1 false))

def ordinaryContinuumClass : Measure (S09.SphereMarked × ℝ) :=
  (S09.sphereMarkedLaw.restrict {z | OrdinaryEnds z}).prod
    (ProbabilityTheory.gaussianReal 0 1)

/-- The marked spatial and volume clauses identify the limit field with the
actual finite maps. They do not prescribe a marginal GFF law by fiat. That
local law is proved by the primary/Palm transfer. Height is half log mass. -/
def IsOrdinaryExtraction {Ω : Type} [MeasurableSpace Ω]
    (x : OrdinaryData Ω) : Prop :=
  StrictMono x.index ∧ IsProbabilityMeasure x.law ∧ (∀ j, 0 < x.unit j) ∧
  Measurable x.limit ∧ Measurable x.height ∧
  (x.law.map (fun ω => (x.limit ω, x.height ω)) ≪ ordinaryContinuumClass) ∧
  (ordinaryContinuumClass ≪ x.law.map (fun ω => (x.limit ω, x.height ω))) ∧
  (∀ i j, Measurable (x.finite i j) ∧
    x.law.map (x.finite i j) = ordinaryLaw (x.perimeter i j)) ∧
  (∀ᵐ ω ∂x.law, ∀ i,
    S09.MarkedComparison (fun j => x.marked i j ω) (x.limit ω) ∧
    Tendsto (fun j => pairAreaUnit (x.perimeter i j) *
      (2 * ((x.finite i j ω).1 + 1) : ℝ)) atTop
      (𝓝 (Real.exp (2 * x.height ω))) ∧ x.NormalizedComparison i ω) ∧
  (∀ ξ : ℝ, ∀ i j q k,
    Measurable (fun ω => (x.observations ξ i ω).value j q k)) ∧
  ∀ ξ : ℝ, ∀ᵐ ω ∂x.law, ∀ i q k,
    Tendsto (fun j => (x.observations ξ i ω).value j q k) atTop
      (𝓝 (liminf (fun j => (x.observations ξ i ω).value j q k) atTop))

/-- All offset maps have the same jointly extracted unit convention. This is
an explicit Section 7 construction obligation, not a metric-rigidity input. -/
def HasOrdinaryUnitTransport {Ω : Type} [MeasurableSpace Ω]
    (x : OrdinaryData Ω) : Prop :=
  ∀ (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
    S17.JointUnitTransport x.law (x.passage ξ.val) (x.metric ξ D) ξ.val

/-- Quantiles index actual extractions, rather than arbitrary ComparisonInput
records. The subtype is a predicate on the data, not a theorem-bearing record. -/
abbrev OrdinaryExtractions (Ω : Type) [MeasurableSpace Ω] :=
  {x : OrdinaryData Ω // IsOrdinaryExtraction x ∧ HasOrdinaryUnitTransport x}

def ordinaryQuantiles (Ω : Type) [MeasurableSpace Ω] (e : QuantileLevels)
    (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric) :
    S18.QuantileInput (OrdinaryExtractions Ω) Ω prototypeChart.1 (fun _ => WalkCode) where
  winding := windingLaw
  traversal := traversalLaw
  εU := e.upper
  εL := e.lower
  ξ := ξ.val
  comparison x := x.val.comparison ξ D
  index x := x.val.index

/-- The paired prototype marginal is fixed before extracting either coordinate. -/
def jointPrototypeLaw (j : ℕ) : Measure (ℝ≥0∞ × ℝ≥0∞) :=
  (ordinaryLaw ((2 : ℝ)^j)).map (fun z =>
    (S17.windingCost palmPassage z 0 shellGeometry prototypeShell,
     S17.traversalCost palmPassage z 0 shellGeometry prototypeShell))

@[simp] theorem ordinaryQuantiles_a (Ω : Type) [MeasurableSpace Ω]
    (e : QuantileLevels) (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric) :
    (ordinaryQuantiles Ω e ξ D).a = quantileSequence e := rfl

end CriticalFK.I01
