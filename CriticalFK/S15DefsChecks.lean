import CriticalFK.S15DefsFlag
import CriticalFK.S15DefsBirth
import CriticalFK.S15DefsBudgets
import CriticalFK.S15DefsTrials
import CriticalFK.S15DefsClocks

noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.S15

/-- Constant portions have ZERO arclength, despite infinitely many parameter
visits to their one point. This rules out counting-time and trace-only mistakes. -/
theorem arcMeasure_const {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (x : X) : arcMeasure (ContinuousMap.const Time x) = 0 := by
  letI : NullSingletonClass (Measure.hausdorffMeasure 1 : Measure X) :=
    Measure.nullSingletonClass_hausdorff X (by norm_num)
  have hn : ∀ᵐ y ∂(Measure.hausdorffMeasure 1 : Measure X), y ≠ x := by
    simp [ae_iff]
  unfold arcMeasure
  calc
    _ = (Measure.hausdorffMeasure 1 : Measure X).withDensity 0 := by
      apply withDensity_congr_ae
      filter_upwards [hn] with y hy
      simp [multiplicity, Set.preimage, Ne.symm hy]
    _ = 0 := withDensity_zero

def testGeometry : ShellGeometry := ⟨2, 3, 1, 4, 1/100, 100, 100, 0⟩
example : testGeometry.Valid := by norm_num [testGeometry, ShellGeometry.Valid]
example : (0 : ℂ) ∈ shellHole testGeometry ⟨0,1,0,0⟩ := by
  norm_num [shellHole, testGeometry]
example : firstCandidate (fun k => k = 0) = some 0 := by simp [firstCandidate]

def atomPrototype : Prototype Unit :=
  ⟨Measure.dirac (), fun _ => 1, fun _ _ k => k = 0, fun _ _ _ => 1⟩
example : atomPrototype.law = Measure.dirac () := by
  simp [Prototype.law, weightedPrototype, atomPrototype]
example (j : ℕ) : atomPrototype.measurement j () = 1 := by
  simp [Prototype.measurement, atomPrototype, prototypeMeasurement, firstCandidate]

/-- A data-only birth comparison can be inhabited without assuming a birth
identity or a probability law. The actual births are S11 objects, not duplicates. -/
def emptyKernelComparison : FreshKernelComparison Unit Unit Unit Unit Unit where
  pairLaw := fun _ _ => 0
  birth := fun _ _ => none
  labels := fun _ _ => (0,0)
  seam := fun _ => ∅
  interior := fun _ _ => ()
  fullKernel := fun _ _ => 0
  integratedKernel := 0
  reroot := fun _ v => v
  payloadProjection := fun _ => ()
  exactSizeLaw := fun _ => 0
  coordinateCount := fun _ => 1
  childCoordinate := fun _ => 0
  retained := fun _ _ _ => 0
example (n : ℕ) : emptyKernelComparison.disk () n = ∅ := rfl

/-- The raw experiment has a witness without asserting any of its target bounds. -/
def emptyRaw : RawReadouts Unit ℂ where
  law := Measure.dirac ()
  area := fun _ _ => volume
  project := fun _ _ => ContinuousMap.id ℂ
  perimeter := fun j => j
  allowedRing := fun _ => False
  ringFamily := fun _ _ _ => ∅
  sphericalAdvance := fun _ _ _ => ∅
  ordinaryTest := fun _ => False
example : emptyRaw.law univ = 1 := by simp [emptyRaw]

/-- The geometric Jordan-annulus predicate has its intended nondegenerate witness. -/
def unitJordanRing : JordanRing ℂ := ⟨⟨Subtype.val, continuous_subtype_val⟩⟩
theorem unitJordanRing_jordan : unitJordanRing.Jordan := Subtype.val_injective

theorem firstExit_const (x : ℂ) (s a : ℝ) (hs : 0 < s) :
    firstExit (ContinuousMap.const Time x) s a = 1 := by
  simp [firstExit, pathAt, not_le_of_gt hs]

theorem completeExits_const (x : ℂ) (s : ℝ) (hs : 0 < s) :
    completeExits (ContinuousMap.const Time x) s = ∅ := by
  simp [completeExits, pathAt, not_le_of_gt hs]

theorem exitClock_const (x : ℂ) (t : ℝ) :
    exitClock (ContinuousMap.const Time x) t = t := by
  have hscale : ∀ s t : ℝ, scaleClock (ContinuousMap.const Time x) s t = 0 := by
    intro s t
    by_cases hs : 0 < s
    · simp [scaleClock, completeExits_const x s hs]
    · simp [scaleClock, completeExits, hs]
  simp [exitClock, unnormalizedClock, hscale]

#print axioms arcMeasure_const
#print axioms atomPrototype
#print axioms gaugeField
#print axioms FreshBirthIdentity
#print axioms flagBackgroundArea
#print axioms unitJordanRing_jordan
#print axioms exitClock_const
end CriticalFK.S15
