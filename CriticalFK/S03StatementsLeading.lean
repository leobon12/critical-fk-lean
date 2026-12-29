import CriticalFK.S03DefsTutte

noncomputable section
open Filter
open scoped Topology
namespace CriticalFK.S03

/-- E3.1a, p.28. The partition asymptotic holds through ALL integer sizes.
from: E3_2, E3_6, U3_core, X-FO (the specialized transfer obligation). -/
def E3_1a : Prop := Tendsto (fun n : ℕ =>
  normalizedZ n * (n:ℝ)^2 * Real.log n ^ 2 / (8*Real.pi^2)) atTop (𝓝 1)

/-- E3.1b, p.28, proved p.33. Vague first counting intensity, including the
closed area endpoints, multiplicities, and signed continuous compact tests.
from: U3_ring, U3_areaError, U3_ringConcentration, U3_scaling, U3_constrained, E3_1a. -/
def E3_1b : Prop := ∀ ψ : ℝ × ℝ → ℝ, IsIntensityTest ψ →
  Tendsto (fun n => loopIntensity n ψ) atTop (𝓝 (limitingIntensity ψ))

/-- P3.1, pp.27–28. Partition function and tested blue-side loop intensity.
from: E3_1a, E3_1b. No joint geometric convergence is asserted. -/
def P3_1 : Prop := E3_1a ∧ E3_1b
end CriticalFK.S03
