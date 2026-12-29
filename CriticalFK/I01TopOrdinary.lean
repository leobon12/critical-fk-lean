import CriticalFK.I01StatementsOrdinaryQuantiles
import CriticalFK.I01StatementsMetric
import CriticalFK.I01StatementsOrdinaryWitness
import CriticalFK.S18

/-! Logical assemblies on the fixed ordinary experiment. -/
noncomputable section
open MeasureTheory Set Filter Topology
namespace CriticalFK.I01

/-- Forgetting the stronger carrier requirement recovers the existence node
used in the top-level common extraction package. -/
theorem OrdinaryExtractionExists_of_standard
    (h : OrdinaryStandardExtractionExists) : OrdinaryExtractionExists := by
  intro j T hj hT
  obtain ⟨Ω,mΩ,_,x,r,hr⟩ := h j T hj hT
  exact ⟨Ω,mΩ,x,r,hr⟩

/-- P9.7, pp.167--170. from: P9_7_no_gap,P9_7_optima. -/
theorem P9_7_of (hgap : P9_7_no_gap) (hopt : P9_7_optima) : P9_7 := by
  intro ξ D hD Ω _ x
  exact S18.P9_7_of (x.val.comparison ξ D)
    (hgap ξ D hD Ω x) (hopt ξ D hD Ω x)

/-- The fixed numerical normalization is an instance of the ordinary model
conclusion; there is no extraction-dependent quantile choice. -/
theorem E9_13_actual_of (h : E9_13_model) : E9_13_actual := by
  intro ξ D hD
  exact h fixedLevels fixedLevels_positive ξ D hD

#print axioms P9_7_of
#print axioms E9_13_actual_of

end CriticalFK.I01
