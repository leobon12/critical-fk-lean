import CriticalFK.P32Definitions
import CriticalFK.F04BoundaryPolarity
import CriticalFK.F04RawCauchy

/-! # Fixed-point polarity, with all left limits and compact separation. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P32

theorem cauchy_pair_exists : ∃ P : Measure PairPath, IsCauchyPairLaw P :=
  F04.raw_cauchy_exists

theorem cauchy_points {P : Measure PairPath} (hP : IsCauchyPairLaw P)
    (side : Bool) {a : ℝ} (ha : a ≠ 0) :
    ∀ᵐ w ∂P,
      (∀ t, coordinate side w t ≠ a ∧
        Function.leftLim (coordinate side w) t ≠ a) ∧
      ∀ M : ℝ≥0, ∃ ε : ℝ, 0 < ε ∧
        ∀ t ≤ M, ε ≤ |coordinate side w t - a| := by
  letI := hP.1
  have hm := F04.measurable_cadlag_evaluation.comp measurable_swap
  cases side
  · exact F04.Boundary.scalar_avoids_all_times hP.2.1 hm.fst
      (fun w => w.2.continuous_comp continuous_fst) hP.2.2.2.2.1 ha
  · exact F04.Boundary.scalar_avoids_all_times hP.2.2.1 hm.snd
      (fun w => w.2.continuous_comp continuous_snd) hP.2.2.2.2.2 ha

#print axioms cauchy_pair_exists
#print axioms cauchy_points
end CriticalFK.P32
