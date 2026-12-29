import CriticalFK.S07DefsRecursiveLaws

/-! The globally measurable loop enumeration (`loopEnumerator`) is now the one used by
`loopAt`, `tilingRecord`, `recursiveTiling`, `tilingLaw` (S07DefsRecursion) themselves;
the names `Canonical` have the same meaning. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.S07

abbrev loopAtCanonical := loopAt
abbrev tilingRecordCanonical := tilingRecord
abbrev recursiveTilingCanonical := recursiveTiling
abbrev tilingLawCanonical := tilingLaw

example (d : S05.D) (F : Node → Option LaunchState) (Γ : ST3.LoopCollection) :
    (tilingRecordCanonical d F Γ).area = d.1.2.1 := rfl

end CriticalFK.S07
