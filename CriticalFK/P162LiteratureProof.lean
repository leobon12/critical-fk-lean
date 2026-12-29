import CriticalFK.P162Literature
import CriticalFK.P162LiteratureInput
import CriticalFK.P162FunctionalLimit

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P162

/-- The specialized literature obligation on p.73, proved by finite-label
coupling, the compensated iid maximal inequality, and cadlag sampling. -/
theorem MarkedCauchyInvariance_proof : MarkedCauchyInvariance := by
  intro q hq μ hμ hm ht hmoment P hp hP z z₀ hz
  let _ := hμ
  let _ := move_probability_of_prefix hm
  have hlog : P33.LogTail q := by
    refine ⟨hq, weight_total_of_probability hq, ht true, ht false, ?_⟩
    obtain ⟨C, _, hC⟩ := hmoment
    exact ⟨C, fun K => (hC K).1⟩
  simpa only [q_path_iid_law hm, mesh] using logTail_functional_limit hlog hp hP hz

end CriticalFK.P162
