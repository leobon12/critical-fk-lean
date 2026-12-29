import CriticalFK.P162Adapters

/-! Definition tests at the endpoints where divisions and clock meshes have
junk values. These identities do not require any probability law. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P162
open S08

lemma reference_start (P : ℝ) (z : ℝ × ℝ) (w : RawSequence) :
    vectorEval (rawSequencePath P z w) 0 = z := by
  unfold rawSequencePath GMCTilings.stepPath
  split_ifs <;>
    simp [vectorEval, GMCTilings.stepFun]

lemma reference_unit_scale (z : ℝ × ℝ) (w : RawSequence) (t : ℝ≥0) :
    vectorEval (rawSequencePath 1 z w) t = z := by
  simp [rawSequencePath, F05.peelingTime, GMCTilings.stepPath, vectorEval]

lemma reference_zero_scale (z : ℝ × ℝ) (w : RawSequence) (t : ℝ≥0) :
    vectorEval (rawSequencePath 0 z w) t = z := by
  simp [rawSequencePath, F05.peelingTime, GMCTilings.stepPath, vectorEval]

lemma stopped_at_zero (p : VectorPath) (t : ℝ≥0) :
    stopVector 0 p t = p 0 := by
  rw [stopVector_eval, min_eq_right (zero_le : (0 : ℝ≥0) ≤ t)]

lemma translated_origin (p : VectorPath) (t : ℝ≥0) :
    vectorEval (translateVector 0 p) t = vectorEval p t := by
  rw [translateVector_eval, zero_add]

end CriticalFK.P162
