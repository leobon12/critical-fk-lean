import CriticalFK.S07DefsCauchy
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.S07

/-- Twice the normalized one-side drift plus negative-offspring cost.
The negative tail is killed, and the origin cutoff is symmetric. -/
def powerCostTruncation (p l ε R : ℝ) : ℝ :=
  (∫ u in -l..-ε, (Real.rpow (1 + u) (p - 2) - 1) / u ^ 2) +
  (∫ u in ε..R, (Real.rpow (1 + u) (p - 2) - 1) / u ^ 2) - 1 / l +
  ∫ u in (0 : ℝ)..l, Real.rpow u (p - 2) / (1 - u) ^ 2

def splitPowerCost (p x ε R : ℝ) : ℝ :=
  powerCostTruncation p x ε R + powerCostTruncation p (1 - x) ε R

def powerCost (p x : ℝ) : ℝ :=
  limUnder ((𝓝[>] (0 : ℝ)) ×ˢ atTop)
    (fun q : ℝ × ℝ => splitPowerCost p x q.1 q.2)

def contractionDrift (p : ℝ) : ℝ := -powerCost p (1 / 2) / 2

/-- Unscaled calculation; h⁻¹=S² is included. -/
def generalPowerTruncation (p x y ε R : ℝ) : ℝ :=
  let S := x + y
  let side := fun l =>
    (∫ u in -l..-ε, (Real.rpow (S + u) (p - 2) - Real.rpow S (p - 2)) / u ^ 2) +
    (∫ u in ε..R, (Real.rpow (S + u) (p - 2) - Real.rpow S (p - 2)) / u ^ 2) -
      Real.rpow S (p - 2) / l +
    ∫ u in (0 : ℝ)..l, Real.rpow u (p - 2) / (S - u) ^ 2
  S ^ 2 / 2 * (side x + side y)

example (p : ℝ) : contractionDrift p = -powerCost p (1 / 2) / 2 := rfl
example (p x ε R : ℝ) : splitPowerCost p x ε R = splitPowerCost p (1-x) ε R := by
  simp only [splitPowerCost, sub_sub_cancel]; ring

end CriticalFK.S07
