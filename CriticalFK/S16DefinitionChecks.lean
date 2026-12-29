import CriticalFK.S16DefsDistortion
import CriticalFK.S16DefsReaders
import CriticalFK.S16DefsSamplers
import CriticalFK.S16DefsGaussianSamplers
import CriticalFK.S16DefsConformal
import CriticalFK.S16DefsLocalReaders
import CriticalFK.S16DefsSurvey
import CriticalFK.S16DefsLocality
import IGBlueprint.Lib.N26_1FinPlate

/-! Small kernel-checked sanity cases for the owned total definitions.
No probabilistic or analytic claim from the paper is assumed in these tests. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S16.Checks

example : distortionTensor (ContinuousLinearMap.id ℝ ℂ) = 1 := by
  have h : differentialMatrix (ContinuousLinearMap.id ℝ ℂ) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [differentialMatrix]
  simp [distortionTensor,h]

example : quarterTurn.transpose * quarterTurn = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [quarterTurn, Matrix.mul_apply, Fin.sum_univ_two]

example {X : Type*} [MeasurableSpace X] (x : X) :
    samplingMeasure (Measure.dirac x) = Measure.dirac x := by simp [samplingMeasure]

example {X : Type*} [MeasurableSpace X] (x : X) (k : ℕ) :
    areaMarkSampler (Measure.dirac x) k univ = 1 := by
  simp only [areaMarkSampler, samplingMeasure, measure_univ, inv_one, one_smul]

example {X : Type*} [MeasurableSpace X] (w : X → ℝ≥0∞) :
    countingSampler [] w = 0 := by simp [countingSampler,samplingMeasure]

example {L X Θ : Type*} [MeasurableSpace L] [MeasurableSpace X] [MeasurableSpace Θ]
    (p m : L → Measure X) (phase : L → Measure Θ) (E : Set (X × X)) :
    centralSampler 0 p m phase E = 0 := by simp [centralSampler,samplingMeasure]

example : survey [0] (fun c _ : ℕ => [c+1]) 1 = [0,1] := by decide

example (a : ℝ) : continuousHalfVersion (fun _ => a) = ContinuousMap.const _ a := by
  ext t
  simp [continuousHalfVersion,continuous_const]

example (b x : ℝ) (hx : x ≤ b) (t : ℝ≥0) :
    tailHeight b x (fun _ => ContinuousMap.const _ 0) t = x := by
  simp only [tailHeight,ContinuousMap.const_apply,add_zero,zero_pow (by decide : 2 ≠ 0)]
  rw [Real.sqrt_sq_eq_abs,abs_of_nonneg (sub_nonneg.mpr hx)]
  ring

example (m K : ℝ) (xy : ℝ × ℝ) (w : SlabNoise) (t : ℝ) (ht : m < t) (hm : 0 < m) :
    slabRadial m K xy w t = tailHeight K xy.2 w.2.2.1 (t-m).toNNReal := by
  have h : ¬t < -m := by linarith
  simp [slabRadial,h,ht]

example : shiftEnergy (fun _ => (0 : ℝ)) = 0 := by simp [shiftEnergy]
example (h : S01.CylinderField) : dirichletPairing (fun _ => 0) h = 0 := by
  have hz : asTest deletedPlane (fun _ => 0) = (0 : Test deletedPlane) :=
    IGBlueprint.Lib.N26_1Fin.asTest_eq 0 (fun _ => rfl)
  simp [dirichletPairing,laplace,hz]

/-- Raw reader witness: the actual field/array types remain the owners' types.
An empty witness family has infinite passage cost, not zero. -/
def emptyExperiment : FieldKernelExperiment Unit (fun _ => Empty) where
  law := Measure.dirac ()
  realField := fun _ => 0
  imaginaryField := fun _ => reduceField S10.commonPeriod (0 : PlaneField)
  array := fun _ => ⟨fun _ _ _ => ∅, fun _ _ => Empty.elim⟩
  coordinate := fun _ j => j
  protectedSet := fun _ => ∅

example : emptyExperiment.law univ = 1 := by simp [emptyExperiment]
example (b j : ℕ) : (emptyExperiment.output b () j).1 = ∞ := by
  simp [FieldKernelExperiment.output,emptyExperiment,S12.ObservationArray.lowerProfile,
    S12.ObservationArray.value]

end CriticalFK.S16.Checks
