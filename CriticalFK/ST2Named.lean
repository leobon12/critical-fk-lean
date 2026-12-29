import CriticalFK.ST2Law

/-! The obligations of ST2 as propositions with a name, so that proofs of single
steps can take them as hypotheses. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.ST2

/-- All clauses of the subcritical set-up, page 4 before Theorem 1.1. from: X-DMS; P11. -/
def SubcriticalSetupAll : Prop := ∀ γ : ℝ, Subcritical γ → SubcriticalSetup γ

/-- Common measurable local versions of the critical metric. from: S02.L2_10. -/
def DGLocalAll : Prop := ∀ (ξ : Ioi (0 : ℝ)) (D : DGMetric), IsCriticalDG ξ D →
  ∀ U : Window, DGLocalRule D U (dgLocal D U)

/-- Theorem 1.1 as printed in italics on page 4: the unique law with the full specification.
from: SubcriticalSetupAll, S01.P2_6, S01.P2_9, S02.U2_6_metric_input, S02.P2_16. -/
def T1_1_plain : Prop :=
  CriticalSphereLaw Pcrit ∧ ∀ P : Law, CriticalSphereLaw P → P = Pcrit

end CriticalFK.ST2
