import CriticalFK.P98Radial
import CriticalFK.S04DefsLimits

/-! P98: the field of the disk converges for almost every sample. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal
set_option autoImplicit false
namespace CriticalFK.P98
open CriticalFK.S04 (drift stripNoiseLaw StripNoise StripField stripShape)

theorem shape_eval {ω : StripNoise} (hω : ∀ a, Continuous (hat 2 a ω.1)) (γ : ℝ) (φ : Test quantumStrip) :
    stripShape γ ω φ = S03F1.comp quantumStrip Complex.exp ω.2 φ + ∫ z, hat 2 (drift γ) ω.1 z.re * φ z := by
  show S03F1.comp quantumStrip Complex.exp ω.2 φ + regular quantumStrip _ φ = _
  rw [S06O2.regular_eval (m := fun z : ℂ => hat 2 (drift γ) ω.1 z.re) ((hω _).comp Complex.continuous_re).continuousOn]

theorem shape_test {ω : StripNoise} (hω : ∀ a, Continuous (hat 2 a ω.1)) (φ : Test quantumStrip) :
    Tendsto (fun γ => stripShape γ ω φ) (𝓝[<] (2 : ℝ)) (𝓝 (stripShape 2 ω φ)) := by
  simp only [shape_eval hω]
  refine tendsto_const_nhds.add ?_
  have hi : ∀ a, Integrable fun z : ℂ => hat 2 a ω.1 z.re * φ z := fun a =>
    S06O2.int_cont_mul ((hω a).comp Complex.continuous_re).continuousOn φ
  have hr : Integrable fun z : ℂ => |z.re| * |φ z| := by
    refine (S06O2.int_cont_mul (m := fun z : ℂ => z.re) Complex.continuous_re.continuousOn φ).abs.congr
      (ae_of_all _ fun z => ?_)
    show |z.re * φ z| = |z.re| * |φ z|
    rw [abs_mul]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hz : Tendsto (fun γ => |drift γ| * ∫ z : ℂ, |z.re| * |φ z|) (𝓝[<] (2 : ℝ)) (𝓝 0) := by
    have := (drift_tendsto.abs).mul_const (∫ z : ℂ, |z.re| * |φ z|)
    rwa [abs_zero, zero_mul] at this
  refine squeeze_zero (fun _ => norm_nonneg _) (fun γ => ?_) hz
  rw [← integral_sub (hi _) (hi _), ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hr.const_mul _) (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, ← sub_mul, abs_mul, drift_two, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hat_lip _ _ _) (abs_nonneg _)

/-- The field converges for almost every sample. -/
theorem shape_tendsto : ∀ᵐ ω ∂stripNoiseLaw, Tendsto (fun γ => stripShape γ ω) (𝓝[<] (2 : ℝ)) (𝓝 (stripShape 2 ω)) := by
  filter_upwards [hat_continuous] with ω hω
  rw [nhds_induced, tendsto_comap_iff, tendsto_pi_nhds]
  exact shape_test hω

end CriticalFK.P98
