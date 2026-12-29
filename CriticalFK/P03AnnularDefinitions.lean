import SupercriticalLQGUniqueness.Uniqueness.Objects.CorrectedEvent.EventPredicate
import SupercriticalLQGUniqueness.Frozen.IsStrongLQGMetric
import SupercriticalLQGUniqueness.Frozen.IsNormalizedWholePlaneGFF

noncomputable section
open Set
open scoped ENNReal
open SupercriticalLQGUniqueness
namespace CriticalFK.P03

/-- A fixed deterministic dyadic scale. -/
def radius (n : ℕ) : Set.Ioi (0 : ℝ) := ⟨(1 / 2 : ℝ) ^ (n + 1), by change 0 < (1 / 2 : ℝ) ^ (n + 1); positivity⟩

/-- The infimal surrounding trace cost in an annulus centered at `z`.
The trace need not be simple; doubling a traversal closes it at twice the cost. -/
def annularCost (D : LSCMetric) (z : ℂ) (n : ℕ) : ℝ≥0∞ :=
  Uniqueness.Objects.CorrectedEvent.around D z ((radius n : ℝ) / 2) (radius n)

def ShortAnnularTraces (D : LSCMetric) (z : ℂ) : Prop :=
  ∀ ε η : ℝ, 0 < ε → 0 < η → ∃ r : ℝ, 0 < r ∧ r < ε ∧
    ∃ (P : ℝ → ℂ) (a b : ℝ), D.IsCurve P a b ∧
      P '' Icc a b ⊆ Uniqueness.Objects.CorrectedEvent.ann z (r / 2) r ∧
      LQGMetric.Disconnects (P '' Icc a b) (Metric.sphere z (r / 2)) (Metric.sphere z r) ∧
      D.len P a b < ENNReal.ofReal η

end CriticalFK.P03
