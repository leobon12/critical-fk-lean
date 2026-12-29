import CriticalFK.P162Reference
import CriticalFK.P162CauchyLaw
import CriticalFK.P162SecondMoment
import CriticalFK.P162LevyMeasure

/-! Exact reduction of the seven-clause statement to path-law convergence.
The convergence is discharged in P162Assembly. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P162
open S08

lemma reference_path_probability (h : S08.E5_1) (P : ℝ) (z : ℝ × ℝ) :
    IsProbabilityMeasure (rawSequenceLaw.map (rawSequencePath P z)) := by
  let _ := (rawSequence_spec h).1
  infer_instance

/-- Clauses 1–4 and 6–7 reduce the assembly to weak convergence on vector J1.
The critical-disk and smoothness dependencies are explicit here. -/
theorem L5_10e_iff_path_test_convergence (h : S08.E5_1)
    (hd : S03.U3_criticalDisk) (hs : S03.U3_smooth) :
    S08.L5_10e ↔
      ∀ P : ℕ → ℝ, (∀ n, 1 < P n) → Tendsto P atTop atTop →
      ∀ z : ℕ → ℝ × ℝ, ∀ z₀, Tendsto z atTop (𝓝 z₀) →
      ∀ F : BoundedContinuousFunction VectorPath ℝ,
        Tendsto (fun n => ∫ w, F w ∂rawSequenceLaw.map (rawSequencePath (P n) (z n)))
          atTop (𝓝 (∫ w, F w ∂rawLimitLaw z₀)) := by
  constructor
  · intro H P hP hPt z z₀ hz
    exact (H.2.2.2.2.1 P hP hPt z z₀ hz).2.2
  · intro H
    refine ⟨(rawSequence_spec h).1, (rawSequence_spec h).2, side_tails hd hs,
      truncated_moments h hd hs, ?_, levy_intensity h hd hs, rawVector_characteristic⟩
    intro P hP hPt z z₀ hz
    refine ⟨fun n => ?_, ?_, H P hP hPt z z₀ hz⟩
    · let _ := reference_path_probability h (P n) (z n)
      infer_instance
    · let _ := rawLimit_probability z₀
      infer_instance

end CriticalFK.P162
