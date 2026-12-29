import CriticalFK.S07StatementsContinuations
import CriticalFK.S07StatementsTilingCanonical

/-! The repairs of P156 are now the statements themselves
(S07DefsRecursiveLaws, S07StatementsContinuations, S07StatementsTiling). The names
`X_repaired` have the same meaning. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.S07

abbrev TreeMarkedLaw_repaired := TreeMarkedLaw
/-- Countable assembly and recursive marginal integration, separated from
proxy covariance. Constants are inherited from one J and accumulate ±2λ.
Repair: children are addressed by the jumps of the length paths, and the law of
the length path of every node is part of the statement.
from: P5_3_complete, L5_6b_complete, P5_7a, X-WangWu target independence, kernel extension. -/
def CountableConstruction_repaired : Prop := CountableConstruction

/-- P5.7, pp.63–65: countably many compatible full branches use one independent
auxiliary GFF, including tours and intrinsic clock; fresh child continuations
have the corner path law of a fresh uniform split and retain the abstract marked
disk kernels under ancestor-length conditioning.
from: P5_3_complete, L5_6b_complete, P5_7a, CountableConstruction_repaired, X-MSW-CPI, X-WangWu. -/
def P5_7_repaired : Prop := P5_7

/-- Measurability and total-mass check for the actual recursion/readout.
Repair: measurability almost everywhere for the law of the input. The maps are built
from a selected signed exploration whose values on a null set are arbitrary, so
measurability everywhere cannot be proved.
from: P5_7_repaired, measurable selected charts/labels, countable product construction,
LoopEnumeration_exists. -/
def RecursiveReadout_measurable_canonical_repaired : Prop := RecursiveReadout_measurable


theorem P5_7_repaired_of (ha : P5_7a) (h : CountableConstruction_repaired) : P5_7_repaired :=
  ⟨h.1, h.2.1, fun c x y hx hy hxy => (ha.2 c).2 x y hx hy hxy, h.2.2⟩

end CriticalFK.S07
