import CriticalFK.P433Weak
import CriticalFK.P88Fields
import CriticalFK.P283Disc

/-! P433, part D: the inverse of the chart of the disk. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.Sk03
open scoped ENNReal NNReal
namespace CriticalFK.P433
open CriticalFK.S04 (stripNoiseLaw StripNoise StripField compactify stripBoundary uncayley drift)
open CriticalFK.P283

theorem im_exp {z : ℂ} (hz : z ∈ points quantumStrip) : 0 < (Complex.exp z).im := S06O2.conf_exp.maps hz

theorem uncay_comp {z : ℂ} (hz : 0 ≤ (Complex.exp z).im) : uncayley (compactify z) = Complex.exp z := P88.uncayley_cayley hz

theorem uncay_cont {w : ℂ} (hw : w ≠ 1) : ContinuousAt uncayley w := by
  unfold uncayley
  exact (continuousAt_const.mul (continuousAt_const.add continuousAt_id)).div (continuousAt_const.sub continuousAt_id)
    (sub_ne_zero.2 (Ne.symm hw))

theorem uncay_far {R : ℝ} : ∀ᶠ w in 𝓝 (1 : ℂ), w ≠ 1 → R < ‖uncayley w‖ := by
  have h1 : Tendsto (fun w : ℂ => ‖1 - w‖) (𝓝 1) (𝓝 0) := by
    have : Continuous fun w : ℂ => ‖1 - w‖ := by fun_prop
    simpa using this.tendsto 1
  have h2 : Tendsto (fun w : ℂ => ‖1 + w‖) (𝓝 1) (𝓝 2) := by
    have : Continuous fun w : ℂ => ‖1 + w‖ := by fun_prop
    have h := this.tendsto 1
    norm_num at h; exact h
  have h3 : (0 : ℝ) < 1 / (|R| + 1) := by positivity
  filter_upwards [h1.eventually (gt_mem_nhds h3), h2.eventually (lt_mem_nhds (show (1 : ℝ) < 2 by norm_num))] with w a1 a2 hw
  have h4 : 0 < ‖1 - w‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hw))
  unfold uncayley
  rw [norm_div, norm_mul, Complex.norm_I, one_mul, lt_div_iff₀ h4]
  have h5 : ‖1 - w‖ * (|R| + 1) < 1 := by rwa [lt_div_iff₀ (by positivity)] at a1
  nlinarith [le_abs_self R, abs_nonneg R]

theorem cpt_one (z : ℂ) (hz : 0 ≤ (Complex.exp z).im) : compactify z ≠ 1 := by
  intro h
  have h1 : (Complex.exp z - Complex.I) / (Complex.exp z + Complex.I) = 1 := h
  have h2 : Complex.exp z + Complex.I ≠ 0 := fun e => by
    have := congrArg Complex.im e; simp only [Complex.add_im, Complex.I_im, Complex.zero_im] at this; linarith
  rw [div_eq_one_iff_eq h2] at h1
  have := congrArg Complex.im h1
  simp only [Complex.add_im, Complex.sub_im, Complex.I_im] at this; linarith

end CriticalFK.P433
