import CriticalFK.S11StatementsClocks
import CriticalFK.P99Critical
import CriticalFK.P130Length

/-! P230: a constant added to the field multiplies the boundary length, for every
field; normalized sampling does not see the factor. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P230

theorem stripLength_shift (h : S04.StripField) (a : ℝ) :
    S04.stripLength 2 (shift h a) = ENNReal.ofReal (Real.exp a) • S04.stripLength 2 h := by
  unfold S04.stripLength
  rw [P130.initial_shift, smul_comm]
  norm_num

theorem lengthSampling_smul {E : Type*} [MeasurableSpace E] (ν : Measure E) {c : ℝ≥0∞}
    (h0 : c ≠ 0) (h1 : c ≠ ⊤) : S11.lengthSampling (c • ν) = S11.lengthSampling ν := by
  unfold S11.lengthSampling
  rw [Measure.smul_apply, smul_eq_mul, ENNReal.mul_inv (.inl h0) (.inl h1), smul_smul,
    mul_right_comm, ENNReal.inv_mul_cancel h0 h1, one_mul]

theorem exp_ne_zero (a : ℝ) : ENNReal.ofReal (Real.exp a) ≠ 0 :=
  (ENNReal.ofReal_pos.2 (Real.exp_pos a)).ne'

/-- U6.weylLength-boundary, without hypotheses. -/
theorem U6_weylLength_boundary_of : S11.U6_weylLength_boundary :=
  ⟨fun _ _ a => ae_of_all _ fun d => stripLength_shift d.1 a,
    fun _ _ ν a _ _ => lengthSampling_smul ν (exp_ne_zero a) ENNReal.ofReal_ne_top⟩

end CriticalFK.P230
