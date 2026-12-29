import CriticalFK.S16DefinitionChecks

/-! Boundary cases and specification checks for the remaining readout interfaces.
Analytic normalization and measurability obligations are in S16DefinitionFacts. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S16.Checks

example (x a : ℂ) (r : ℝ) : outerRadius (fun _ => a) x r = 0 := by
  simp [outerRadius]

example (f : ℂ → ℂ) (x : ℂ) :
    innerRadius f x 0 = 0 := by
  letI : Nonempty (Metric.sphere x 0) := ⟨⟨x,by simp⟩⟩
  have hy (y : Metric.sphere x 0) : (y : ℂ) = x :=
    dist_eq_zero.mp (Metric.mem_sphere.mp y.property)
  simp [innerRadius,hy]

example (a x : ℂ) : fieldDistortion (fun _ => a) x = 0 := by
  simp [fieldDistortion,distortionTensor,differentialMatrix]

example (f : ℂ → ℂ) (K : ℝ≥0∞) : HasQuarterBound f ∅ K := by
  simp [HasQuarterBound]

example (x : ℂ) : logBallReader 0 0 1 x = 0 := by simp [logBallReader]
example (μ : Measure ℂ) (m η : ℝ) : testedLogBallReader μ m η (fun _ => 0) = 0 := by
  simp [testedLogBallReader]
example (E : Set ℂ) (H : ST2.HMinusOne) : AgreeOff E H H := fun _ _ => rfl
example {F L : Type*} [MeasurableSpace F] [MeasurableSpace L] (r : F → L) :
    IsLocalReader r r := ⟨id,measurable_id,rfl⟩

example {X : Type*} [MeasurableSpace X] (μ ν : Measure X) :
    oppositeEndSampler μ ν ∅ = 0 := by simp [oppositeEndSampler,samplingMeasure]
example (a : ℕ → ℝ) (n : ℕ) (i : Fin n) : sourcePrefix a n i = a i := rfl
example : novelBirths [0,2] [1,1,2,3,1] = [1,3] := by decide

example (a b : ℝ) : ContinuousMap.const ℝ≥0 a ∈ avoidsBarrier b ↔ a < b := by
  simp [avoidsBarrier]
example (m K : ℝ) : slabSampler m K 0 = 0 := by simp [slabSampler]
example : maximumSampler 0 0 = 0 := by simp [maximumSampler]
example (z : ℂ) : laplace (fun _ => 0) z = 0 := by simp [laplace]
example (U : Window) : smoothInteriorShift U (fun _ => 0) := by
  refine ⟨contDiff_const,?_,?_⟩
  · exact HasCompactSupport.zero
  · simp
example (U : Window) (h : S01.CylinderField) :
    exteriorReader U h = restrictField (win (points deletedPlane \ closure (points U))) h := rfl

example (x : ℂ) (r L : ℝ) : x ∈ rectangle x r L 1 ↔ 0 < L := by
  constructor
  · rintro ⟨s,hs,t,ht,heq⟩
    linarith [hs.1,hs.2]
  · intro hL
    refine ⟨0,?_,0,?_,?_⟩
    · constructor <;> linarith
    · constructor <;> norm_num
    · simp
example (x : ℂ) (r L : ℝ) (v : ℂ) :
    x + (r : ℂ) * (((L/2 : ℝ) : ℂ) * v) ∈ rectangleEnd x r L v 1 := by
  refine ⟨0,by constructor <;> norm_num,?_⟩
  simp
example (f : ST2.Sphere ≃ₜ ST2.Sphere) :
    planarVersion f = fun z => (f (pt z)).elim 0 id := rfl
example (i : Fin 4) : directionalReader (fun _ _ _ => 0) i = 0 := by
  simp [directionalReader]
example : tensorReader (fun _ _ _ => 0) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tensorReader,directionalReader]
example (b : Fin 3 → ST2.Sphere) :
    (prescribedNormalization b).symm = ST2.normalizingMap b := rfl
example : (0 : ℂ) ∈ points unitWindow := by
  change (0 : ℂ) ∈ interior (Metric.ball 0 1)
  rw [Metric.isOpen_ball.interior_eq]
  simp
example (h : Fld unitWindow) :
    unitMass h = (S01.criticalChaos h (Metric.ball (0 : ℂ) (1/4))).toReal := rfl

example {F Y : Type*} [MeasurableSpace F] [MeasurableSpace Y]
    (K : Kernel F (ℕ → Y)) : ProductKernel K (fun _ => False) := by
  intro s hs
  exact hs.elim
example (F : PlaneField × S10.AuxiliaryField) (U : Window) :
    (localFields U F).1 = restrictField U F.1 := rfl
example : emptyExperiment.fields () =
    (0,reduceField S10.commonPeriod (0 : PlaneField)) := rfl

end CriticalFK.S16.Checks
