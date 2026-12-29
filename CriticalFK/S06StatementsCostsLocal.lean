import CriticalFK.S06DefsChains

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LQGMetric IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.S06
open CriticalFK.S04

/-- U4.6-costs, p.47, local/endpoint-tilted part: actual weighted Whitney
connectors have all upper moments, and unweighted annular crossings have all
inverse moments after their respective Qgamma/Q0 normalizations. No diameter
or point-to-point all-moment assertion is made.
from: U4_6_costs, local Neumann/whole-plane Gaussian comparison,
U4_6_weight, Holder with exponential supremum moments of the residual field. -/
def U4_6_costs_whitney : Prop :=
  ∀ B > 0, ∀ p > 0, ∃ γ₀ ∈ Ioo gamma0 (2 : ℝ), ∃ C > 0,
    ∀ γ ∈ Ioc γ₀ (2 : ℝ), ∀ n : ℕ, ∀ x ∈ enlargedInterval, ∀ lam : ℝ, |lam| ≤ B →
      let t := (n : ℝ) + 4
      let N := fun h => ENNReal.ofReal
        (Real.exp (xi0 * (semicircleAverage h t x - LQGMetric.Q γ * t)))
      let N₀ := fun h => ENNReal.ofReal
        (Real.exp (xi0 * (semicircleAverage h t x - Q0 * t)))
      let across := fun h => setCost (localProxy hWin (restrictField hWin h))
        {z | scale n / 2 < dist z (boxCenter n x) ∧ dist z (boxCenter n x) < 3 * scale n}
        (Metric.sphere (boxCenter n x) (scale n))
        (Metric.sphere (boxCenter n x) (2 * scale n)) / N₀ h
      AEMeasurable across (gaussianTilt lam t x) ∧
      AEMeasurable (fun h => nodeCost (modelProxy γ h) n x / N h) (gaussianTilt lam t x) ∧
      moment (gaussianTilt lam t x) across (-p) ≤ ENNReal.ofReal C ∧
      moment (gaussianTilt lam t x) (fun h => nodeCost (modelProxy γ h) n x / N h) p ≤ ENNReal.ofReal C
end CriticalFK.S06
