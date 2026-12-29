import CriticalFK.F03ComplexRoot
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.RealDeriv

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology

namespace CriticalFK.F03

/-- A function with derivative tending to zero grows sublinearly on the positive ray. -/
lemma isLittleO_of_derivative_tendsto_zero {f f' : ℝ → ℂ}
    (hd : ∀ᶠ x in atTop, HasDerivAt f (f' x) x)
    (hl : Tendsto f' atTop (𝓝 0)) :
    Asymptotics.IsLittleO atTop f (fun x : ℝ => (x : ℂ)) := by
  apply Asymptotics.IsLittleO.of_bound
  intro ε hε
  have hε2 : 0 < ε / 2 := by linarith
  have hbound : ∀ᶠ x in atTop, ‖f' x‖ < ε / 2 :=
    hl.norm.eventually (eventually_lt_nhds (by simpa using hε2))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hd.and hbound)
  let M := max N 0
  have hM0 : 0 ≤ M := le_max_right _ _
  have hMN : N ≤ M := le_max_left _ _
  filter_upwards [eventually_ge_atTop M, eventually_ge_atTop (2 * ‖f M‖ / ε)] with x hx hxlarge
  have hx0 : 0 ≤ x := hM0.trans hx
  have hg : ‖f x - f M‖ ≤ (ε / 2) * (x - M) := by
    apply norm_image_sub_le_of_norm_deriv_le_segment'
      (fun y hy => ((hN y (hMN.trans hy.1)).1).hasDerivWithinAt)
      (fun y hy => (hN y (hMN.trans hy.1)).2.le) x ⟨hx, le_rfl⟩
  have hconst : ‖f M‖ ≤ (ε / 2) * x := by
    have h := (div_le_iff₀ hε).mp hxlarge
    nlinarith
  have hn := norm_add_le (f x - f M) (f M)
  rw [sub_add_cancel] at hn
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx0]
  nlinarith [mul_nonneg hε.le hM0]

lemma tendsto_div_of_derivative_tendsto {f f' : ℝ → ℂ} {L : ℂ}
    (hd : ∀ᶠ x in atTop, HasDerivAt f (f' x) x)
    (hl : Tendsto f' atTop (𝓝 L)) :
    Tendsto (fun x : ℝ => f x / (x : ℂ)) atTop (𝓝 L) := by
  let g : ℝ → ℂ := fun x => f x - (x : ℂ) * L
  have hgd : ∀ᶠ x in atTop, HasDerivAt g (f' x - L) x := by
    filter_upwards [hd] with x hx
    convert! hx.fun_sub (((hasDerivAt_id x).ofReal_comp).mul_const L) using 1
    simp
  have hgl : Tendsto (fun x => f' x - L) atTop (𝓝 0) := by
    simpa using hl.sub_const L
  have hsmall := isLittleO_of_derivative_tendsto_zero hgd hgl
  have hzero := hsmall.tendsto_div_nhds_zero
  have he : (fun x : ℝ => g x / (x : ℂ)) =ᶠ[atTop]
      (fun x : ℝ => f x / (x : ℂ) - L) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hn : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
    dsimp [g]
    field_simp
  have h := (hzero.congr' he).add_const L
  simpa only [sub_add_cancel, zero_add] using h

end CriticalFK.F03
