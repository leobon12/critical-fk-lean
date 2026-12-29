import CriticalFK.P162Components
import CriticalFK.P162LiteratureProof

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P162
open S08

/-- All seven clauses, using the explicit analytic predecessors. -/
theorem L5_10e_of_analytic (h : S08.E5_1)
    (hd : S03.U3_criticalDisk) (hs : S03.U3_smooth) : S08.L5_10e := by
  refine (L5_10e_iff_path_test_convergence h hd hs).mpr ?_
  intro P hp hP z z₀ hz
  have H := MarkedCauchyInvariance_proof
    (sideWeight S03.cStar S03.f S03.gTilde) sideWeight_nonneg
    rawSequenceLaw (rawSequence_spec h).1 (rawSequence_spec h).2
    (side_tails hd hs) (truncated_moments h hd hs) P hp hP z z₀ hz
  exact H.2.2

end CriticalFK.P162
