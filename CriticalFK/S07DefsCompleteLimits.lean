import CriticalFK.S07DefsLimitLaws

/-! The complete-record version of the limits is the only one now: the coupling is a
measure on the samples and the limit is read from its sample (S07DefsConvergence).
The names of the earlier second version remain, with the same meaning. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.S07

abbrev CompleteCoupledLimit := CoupledLimit
abbrev IsGeometricLimit_complete := IsGeometricLimit
abbrev FullExtraction_complete := FullExtraction

end CriticalFK.S07
