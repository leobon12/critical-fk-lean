import CriticalFK.S09StatementsAssembly
import CriticalFK.S09StatementsBoundary

/-! Small compiled witnesses and extreme cases. These prove no paper
theorem and do not assume any statement-valued obligation. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.S09

def constantComparisonData : ComparisonData (fun _ => Unit) ℝ where
  flags := fun _ _ => univ
  cells := fun _ _ => univ
  limitCell := fun _ => {0}
  observation := fun _ _ _ => ()
  limitObservation := fun _ _ => 0
  assignments := fun _ _ => {0}

example : AssignmentMesh constantComparisonData := by
  constructor
  · intro n x
    exact Set.singleton_nonempty 0
  · intro ε hε
    filter_upwards [] with n
    intro f x y hx hy a ha b hb
    have ha' : a = 0 := ha
    have hb' : b = 0 := hb
    simpa [ha', hb'] using hε

def emptyOccurrenceReadout : OccurrenceReadout where
  word := fun _ => none
  finiteRecord := fun _ => ⟨⟨0,0⟩, [], fun _ => none⟩
  frontier := fun _ => ⟨0, S03.pointDisk⟩
  vertex := fun _ _ => 0

example : (emptyOccurrenceReadout.frontier 0).1 = 0 := rfl

def constantPresentation (x : ℕ → FiniteSample) : ComparisonPresentation x where
  quotient := ContinuousMap.const _ OnePoint.infty
  source := fun n => ContinuousMap.const _
    (ST1.flagInclusion (ST1.representative (x n).2.1).1.val
      (ST1.root (x n).1, false) (ST1.triangleCorner 0))
  data := {
    flags := fun _ _ => univ
    cells := fun _ _ => univ
    limitCell := fun _ => {OnePoint.infty}
    observation := fun n _ _ => ST1.flagInclusion (ST1.representative (x n).2.1).1.val
      (ST1.root (x n).1, false) (ST1.triangleCorner 0)
    limitObservation := fun _ _ => OnePoint.infty
    assignments := fun _ _ => {OnePoint.infty} }
  localPairs := fun _ _ => {(OnePoint.infty, OnePoint.infty)}

example (x : ℕ → FiniteSample) (z : ST3.Sphere) :
    (constantPresentation x).quotient z = OnePoint.infty := rfl

def emptyTourRouting (x : ℕ → FiniteSample) (y : SphereSample) : TourRouting x y where
  tour := fun n _ => ContinuousMap.const _
    (ST1.flagInclusion (ST1.representative (x n).2.1).1.val
      (ST1.root (x n).1, false) (ST1.triangleCorner 0))
  matchLoop := fun _ _ => none
  cell := fun _ => ∅
  address := fun _ _ => 0
  error := fun _ => 0

example (x : ℕ → FiniteSample) (y : SphereSample) (n : ℕ) :
    (emptyTourRouting x y).error n = 0 := rfl

example {E F : Type} [MeasurableSpace E] [MeasurableSpace F] :
    GoodSubsequences (fun _ => (0 : Measure E)) (0 : Measure F) (fun _ _ _ => True) := by
  refine ⟨tendsto_const_nhds, ?_⟩
  intro h
  exact (h (by simp)).elim

example : cyclicSeparation 10 0 9 = 1 := by decide
example : cyclicSeparation 10 0 5 = 5 := by decide
example : cyclicSeparation 1 0 0 = 0 := by decide
example : maximalPinch S03.pointDisk = 0 := maximalPinch_zero _

example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (N : Ω → ℕ) :
    exactVolumeIntensity μ N 0 = 0 := by
  have h : exactVolumeMultiplier N 0 = 0 := by
    funext x
    simp [exactVolumeMultiplier]
  simp [exactVolumeIntensity, h]

example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) :
    inverseCountIntensity μ (fun _ => 0) = 0 := by simp [inverseCountIntensity]

example (a : Fin 2 → ℝ) (v : ℝ) :
    substituteAncestorMass (fun _ : Fin 2 => true) a v 0 - a 0 =
      substituteAncestorMass (fun _ : Fin 2 => true) a v 1 - a 1 := by
  simp [substituteAncestorMass]

example (k l : ℕ) : basePairWeight 0 k l = 0 := by
  simp [basePairWeight, S03.normalizedZ, S03.Z]

example (x : FiniteMarked) : (markedLoopRoot x).map = x.1.2.1 := rfl

example (s : ST3.Sphere) : boundaryLabel (constantContour s) contourStart 0 = s := rfl

end CriticalFK.S09
