import CriticalFK.S18StatementsAccounting
import CriticalFK.P372Measurable

/-! The raw cost maps are measurable before taking their pushforwards. -/
noncomputable section
open MeasureTheory
namespace CriticalFK.P375

theorem Owner_cost_versions_of : S18.Owner_cost_versions := by
  intro Ω _ O W μ E g s hμ hE j
  obtain ⟨hw, ht⟩ := P372.passage_budget_measurable_of Ω O W E hE g s j
  exact ⟨hw, ht, (Measure.isProbabilityMeasure_map_iff hw.aemeasurable).2 hμ,
    (Measure.isProbabilityMeasure_map_iff ht.aemeasurable).2 hμ⟩

end CriticalFK.P375
