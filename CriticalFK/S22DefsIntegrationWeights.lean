import CriticalFK.S22DefsIntegration
import CriticalFK.S21DefsCounting

noncomputable section
open scoped BigOperators ENNReal Classical
namespace CriticalFK.S22

/-- Largest first-core normalization cost for one fixed forced position.
There is one fractional power, however many ancestors enclose the move. -/
def IntegrationPlan.positionWeight {n e k w f H : ℕ}
    (p : IntegrationPlan n e k w f H) (θ : ℝ) (i : Fin f) : ℝ :=
  sSup ({1} ∪ Set.range (fun a : Fin w =>
    if (p.forcedTime i : ℤ) ∈ p.core a then
      (p.scales.r (p.finest i) / p.scales.r ((p.tests a).level+1))^θ else 1))

def IntegrationPlan.forcedPayment {n e k w f H : ℕ}
    (p : IntegrationPlan n e k w f H) (θ c : ℝ) : ℝ≥0∞ :=
  ∏ i, ENNReal.ofReal ((p.scales.r (p.finest i))⁻¹ *
    Real.exp (-c*p.scales.g*(p.finest i-p.coarsest i : ℕ)) * p.positionWeight θ i)

/-- All data for a finite sum can vary with the exact representatives, group
partition and positions. No gain depending on the summation variable is pulled
outside; a deterministic lower bound G is supplied in the statement. -/
def integratedPlanSum {I : Type*} [Fintype I]
    {n e k w f H : I → ℕ} (p : (i : I) → IntegrationPlan (n i) (e i) (k i) (w i) (f i) (H i))
    (A c : ℝ) : ℝ≥0∞ := ∑ i, (p i).mass A c

example {n e k w H : ℕ} (p : IntegrationPlan n e k w 0 H) (θ c : ℝ) :
    p.forcedPayment θ c = 1 := by simp [IntegrationPlan.forcedPayment]
example {n e k f H : ℕ} (p : IntegrationPlan n e k 0 f H) (θ : ℝ) (i : Fin f) :
    p.positionWeight θ i = 1 := by simp [IntegrationPlan.positionWeight]

end CriticalFK.S22
