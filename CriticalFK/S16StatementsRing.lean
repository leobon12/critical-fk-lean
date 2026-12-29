import CriticalFK.S16DefsConformal

/-! General variational step used to assemble the continued Corollary 8.4. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal
namespace CriticalFK.S16

local instance : MetricSpace ST2.Sphere := IGBlueprint.Lib.CurveBorel.sphMetric

/-- A common positive crossing-length lower bound and finite positive energy
give a common positive extremal-length bound for EVERY family with that budget.
from: X-EL; the variational definition owned by S15.
The same c is used for all families, locations, radii and eventual indices. -/
def DensityVariationalBound : Prop :=
  ∀ a E : ℝ≥0∞, 0 < a → 0 < E → E < ∞ →
    ∃ c : ℝ≥0∞, 0 < c ∧ ∀ Γ : Set (S15.Curve ST2.Sphere),
      ELBudget Γ a E → c ≤ S15.extremalLength S15.roundArea Γ

end CriticalFK.S16
