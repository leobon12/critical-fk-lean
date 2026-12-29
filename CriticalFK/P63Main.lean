import CriticalFK.P63Normalization

/-! The sphere seen from an area sample. The annulus has logarithmic width one.
Its weighted planar volume is `bandMass`; in polar coordinates this is `2 * π`.
The variance-one radial occupation factor is `1 / (Q - γ)`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Real
namespace CriticalFK.P63

/-- The sphere version of the rooted bead formula, with no skeleton hypotheses. -/
theorem Rooted_of : CriticalFK.S33.Rooted := by
  intro γ hγ
  let a := MoT.coneDrift γ (4 - γ ^ 2)
  let C : ℝ≥0∞ := ENNReal.ofReal (√2 * a)⁻¹ * bandMass * ENNReal.ofReal (√2)
  have ha : 0 < √2 * a := mul_pos sqrt_two_pos (sphere_drift_pos hγ)
  have h0 : ENNReal.ofReal (√2 * a)⁻¹ ≠ 0 := ENNReal.ofReal_ne_zero_iff.2 (inv_pos.2 ha)
  have hs : ENNReal.ofReal (√2) ≠ 0 := ENNReal.ofReal_ne_zero_iff.2 sqrt_two_pos
  refine ⟨C, mul_ne_zero (mul_ne_zero h0 bandMass_pos.ne') hs,
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top bandMass_lt_top.ne) ENNReal.ofReal_ne_top,
    fun F hF hC => ?_⟩
  rw [left_final hγ hF hC, right_final hγ hF]
  dsimp [C, a]
  simp only [mul_assoc, fr]

end CriticalFK.P63
