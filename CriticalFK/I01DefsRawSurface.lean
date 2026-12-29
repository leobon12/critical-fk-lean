import CriticalFK.I01DefsRetention
import CriticalFK.S09DefsMarked
import Mathlib.Probability.Distributions.Gaussian.Real

/-! The unconditioned pair and its spatial comparison use the same finite
maps, placements and limiting sphere. No conformality or EL estimate is data. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.I01

structure RawSurfaceData (Ω : Type) [MeasurableSpace Ω] where
  primary : PrimaryData Ω
  sphere : Ω → S09.SphereMarked
  height : Ω → ℝ

def pairContinuumClass : Measure (S09.SphereMarked × ℝ) :=
  (S09.sphereMarkedLaw.restrict {z | z.2.2 = false}).prod
    (ProbabilityTheory.gaussianReal 0 1)

namespace RawSurfaceData
variable {Ω : Type} [MeasurableSpace Ω]

def restrict (x : RawSurfaceData Ω) (r : ℕ → ℕ) : RawSurfaceData Ω where
  primary :=
    { law := x.primary.law
      scale := x.primary.scale ∘ r
      finite j := x.primary.finite (r j)
      limit := x.primary.limit
      placement ω j := x.primary.placement ω (r j) }
  sphere := x.sphere
  height := x.height

def finiteMarked (x : RawSurfaceData Ω) (j : ℕ) (ω : Ω) : S09.FiniteMarked :=
  let z := x.primary.finite j ω
  ⟨⟨ST4.size z.1,z.2.1.1⟩,((markedLoop z).loop,false)⟩

def realField (x : RawSurfaceData Ω) (ω : Ω) : PlaneField :=
  shift (ST2.localField 2 (x.sphere ω).1.1.1.1) (x.height ω)

/-- Every geometric clause uses primary.placement, including the marked loop.
An unrelated witness to S09.MarkedComparison would not suffice here. -/
def SpatialComparison (x : RawSurfaceData Ω) (ω : Ω) : Prop :=
  (∀ j, S09.PositivePlacement (x.finiteMarked j ω).1 (x.primary.placement ω j)) ∧
  S09.placedFlagMesh (fun j => (x.finiteMarked j ω).1) (x.primary.placement ω) ∧
  S09.FiniteWeakly (fun j => S09.placedArea (x.finiteMarked j ω).1
    (x.primary.placement ω j)) ((x.sphere ω).1.1.1.2 : Measure ST1.Sphere) ∧
  S09.FullLoopComparison (fun j => (x.finiteMarked j ω).1)
    (x.sphere ω).1 (x.primary.placement ω) ∧
  (∀ i : Fin 3, Tendsto (fun j =>
    x.primary.placement ω j ((x.primary.finite j ω).2.1.1.2.val i)) atTop
      (𝓝 ((x.sphere ω).1.2 i))) ∧
  (∃ η : ℕ → ST3.ParametrizedLoop,
    (∀ j, Function.Injective (η j) ∧ Set.range (η j) =
      x.primary.placement ω j '' ST1.interfaceTrace
        (ST1.representative (x.primary.finite j ω).2.1.1.1).1.val
        (ST1.representative (x.primary.finite j ω).2.1.1.1).2
        (markedLoop (x.primary.finite j ω)).loop) ∧
    Tendsto (fun j => ST3.dLoop (ST3.loopOf (η j)) (x.sphere ω).2.1) atTop (𝓝 0)) ∧
  S09.MarkedComparison (fun j => x.finiteMarked j ω) (x.sphere ω) ∧
  Tendsto (fun j => pairAreaUnit (x.primary.scale j) *
    (2 * ((x.primary.finite j ω).1 + 1) : ℝ)) atTop
      (𝓝 (Real.exp (2 * x.height ω)))

end RawSurfaceData

/-- The measure class is a positive weighting of the actual marked critical
sphere law. It is not the independent Gaussian gauge of S15. -/
def IsRawSurfaceExtraction {Ω : Type} [MeasurableSpace Ω]
    (x : RawSurfaceData Ω) : Prop :=
  IsMarkedPrimaryExtraction x.primary ∧ Measurable x.sphere ∧ Measurable x.height ∧
  (x.primary.law.map (fun ω => (x.sphere ω,x.height ω)) ≪ pairContinuumClass) ∧
  (pairContinuumClass ≪ x.primary.law.map (fun ω => (x.sphere ω,x.height ω))) ∧
  ∀ᵐ ω ∂x.primary.law, x.SpatialComparison ω

end CriticalFK.I01
