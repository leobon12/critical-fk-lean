import CriticalFK.S13StatementsProjection

noncomputable section
open MeasureTheory ProbabilityTheory
namespace CriticalFK.S13

section Common
variable {C Types X Y S U I G : Type} [Countable C] [Countable Types]
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace S]
  [MeasurableSpace U] [MeasurableSpace I] [MeasurableSpace G]
  [StandardBorelSpace U] [Nonempty U] [StandardBorelSpace G]

/-- U7.4-common-versions, pp.122,125. Within ONE common extraction, all charts
use one family of reference laws and projectors indexed by the countable local
types. The number of blocks may vary with the chart; no uniform bound is imposed.
from: D7.14, L7.15, U7.4-data; countable common extraction.
Different common extractions may give different families; null fibers are fixed
by the same F08 algorithm rather than separately reselected for each comparison. -/
def U7_4_common_versions (blocks : C → ℕ)
    (D : (c : C) → ChartExperiment (blocks c) X Y S U I G)
    (localType : (c : C) → Fin (blocks c) → Types) : Prop :=
  ∃ (μ : Types → Measure (S × U)) (g : Types → U × I → G),
    (∀ t, IsProbabilityMeasure (μ t)) ∧ (∀ t, Measurable (g t)) ∧
    ∀ c b, (D c).reference b = μ (localType c b) ∧
      (D c).project b = g (localType c b)

/-- T7.17-common, p.125. The full countable chart library has one family of
reference versions and the whole-tree product law on each supported chart.
from: U7.4-common-versions and T7.17 for every chart of the common extraction.
This explicitly retains the version-consistency quantifier needed later. -/
def T7_17_common (blocks : C → ℕ)
    (D : (c : C) → ChartExperiment (blocks c) X Y S U I G)
    (localType : (c : C) → Fin (blocks c) → Types) : Prop :=
  U7_4_common_versions blocks D localType ∧ ∀ c, T7_17 (D c)

end Common
end CriticalFK.S13
