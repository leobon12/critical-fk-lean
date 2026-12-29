import CriticalFK.P284Seen

/-! P284: what the chains need to know about the measure `ν` of their beads: σ-finite, seen beads, power tails of both lengths with the
exponent `b < 1`, rule for constants. `P284Nu` proves it for `D_{(κ+2)/2}` from `Q3_lengths`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
open CriticalFK.S41

namespace CriticalFK.P284

/-- Data of the measure of the beads. -/
structure BD (γ b : ℝ) (ν : Measure HField) : Prop where
  γpos : 0 < γ
  bpos : 0 < b
  blt : b < 1
  sf : SigmaFinite ν
  ok : ∀ᵐ h ∂ν, Ok γ h
  tail : ∀ s, ∃ K : ℝ, 0 < K ∧ ∀ z : ℝ, 0 < z → ν {h | ENNReal.ofReal z < len γ s h} = ENNReal.ofReal (K * z ^ (-b))
  shift : ∀ a : ℝ, ν.map (fun h => IGBlueprint.shift h a) = ENNReal.ofReal (Real.exp (γ / 2 * b * a)) • ν

end CriticalFK.P284
