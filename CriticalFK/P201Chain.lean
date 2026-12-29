import CriticalFK.P25Push
import IGBlueprint.Lib.ExtMillerWuWh
import Mathlib.Analysis.Calculus.MeanValue

/-! P201: conformal maps of the half-plane: a vertical chain whose steps decay has a short image. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric IGBlueprint
open IGBlueprint.Lib.ExtMillerWu (kK one_le_kK half_dist)
open scoped ENNReal
namespace CriticalFK.P201
open CriticalFK.P25

/-- The size of the image of the neighbourhood of a point. -/
def sz (F : ℂ → ℂ) (z : ℂ) : ℝ := z.im * ‖deriv F z‖

variable {F : ℂ → ℂ}

theorem sz_nonneg {z : ℂ} (hz : z ∈ H) : 0 ≤ sz F z := mul_nonneg (le_of_lt hz) (norm_nonneg _)

/-- Points of a small ball have comparable sizes. -/
theorem sz_le (hd : DifferentiableOn ℂ F H) (hi : InjOn F H) {z w : ℂ} (hz : z ∈ H)
    (hw : dist w z ≤ z.im / 2) : w ∈ H ∧ z.im / 2 ≤ w.im ∧ w.im ≤ 3 / 2 * z.im ∧
      sz F z ≤ 2 * kK * sz F w ∧ ‖F w - F z‖ ≤ kK * sz F z := by
  have h0 : 0 < z.im := hz
  have h1 := (Complex.abs_im_le_norm (w - z)).trans (le_of_eq_of_le (dist_eq_norm w z).symm hw)
  rw [Complex.sub_im, abs_le] at h1
  have h2 := half_dist hd hi hz hw
  have h3 : z.im / 2 ≤ w.im := by linarith [h1.1]
  refine ⟨show 0 < w.im by linarith, h3, by linarith [h1.2], ?_, h2.2⟩
  unfold sz
  have hk := one_le_kK
  calc z.im * ‖deriv F z‖ ≤ (2 * w.im) * (kK * ‖deriv F w‖) :=
        mul_le_mul (by linarith) h2.1 (norm_nonneg _) (by linarith)
    _ = _ := by ring

theorem vert_mem (x : ℝ) {y : ℝ} (hy : 0 < y) : (x + y * Complex.I : ℂ) ∈ H :=
  show 0 < (x + y * Complex.I : ℂ).im by simpa

theorem vert_im (x y : ℝ) : (x + y * Complex.I : ℂ).im = y := by simp
theorem vert_re (x y : ℝ) : (x + y * Complex.I : ℂ).re = x := by simp

/-- **The vertical chain.** -/
theorem chain (hd : DifferentiableOn ℂ F H) (x : ℝ) {y₀ s M θ : ℝ} (h0 : 0 < y₀) (hs : y₀ ≤ s) (hθ : 0 < θ)
    (hM : 0 ≤ M) (h : ∀ y ∈ Icc y₀ s, sz F (x + y * Complex.I) ≤ M * (y / s) ^ θ) :
    ‖F (x + s * Complex.I) - F (x + y₀ * Complex.I)‖ ≤ M / θ := by
  have hs0 : 0 < s := h0.trans_le hs
  set f : ℝ → ℂ := fun y => F (x + y * Complex.I) - F (x + y₀ * Complex.I) with hf
  have hd1 : ∀ y : ℝ, 0 < y → HasDerivAt f (deriv F (x + y * Complex.I) * Complex.I) y := fun y hy => by
    have h1 : HasDerivAt F (deriv F (x + y * Complex.I)) (x + y * Complex.I) :=
      (hd.differentiableAt (QuantumZipper.isOpen_H.mem_nhds (vert_mem x hy))).hasDerivAt
    have h2 : HasDerivAt (fun y : ℝ => (x + y * Complex.I : ℂ)) Complex.I y := by
      have := ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I).const_add (x : ℂ)
      simpa using this
    exact (h1.comp y h2).sub_const _
  set g : ℝ → ℝ := fun y => M / θ * ((y / s) ^ θ - (y₀ / s) ^ θ) with hg
  have hd2 : ∀ y : ℝ, 0 < y → HasDerivAt g (M * (y / s) ^ θ / y) y := fun y hy => by
    have h3 : HasDerivAt (fun y : ℝ => y / s) (1 / s) y := (hasDerivAt_id y).div_const s
    have h4 := (((h3.rpow_const (p := θ) (Or.inl (by positivity))).sub_const ((y₀ / s) ^ θ)).const_mul (M / θ))
    refine h4.congr_deriv ?_
    rw [Real.rpow_sub_one (by positivity)]
    field_simp
  have key : ‖f s‖ ≤ g s := by
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary' (f := f)
      (f' := fun y => deriv F (x + y * Complex.I) * Complex.I) (a := y₀) (b := s) (B := g)
      (B' := fun y => M * (y / s) ^ θ / y)
      (fun y hy => (hd1 y (h0.trans_le hy.1)).continuousAt.continuousWithinAt)
      (fun y hy => (hd1 y (h0.trans_le hy.1)).hasDerivWithinAt) (by simp [hf, hg])
      (fun y hy => (hd2 y (h0.trans_le hy.1)).continuousAt.continuousWithinAt)
      (fun y hy => (hd2 y (h0.trans_le hy.1)).hasDerivWithinAt) (fun y hy => ?_) ⟨hs, le_rfl⟩
    have hy0 : 0 < y := h0.trans_le hy.1
    rw [norm_mul, Complex.norm_I, mul_one, le_div_iff₀ hy0, mul_comm]
    have := h y ⟨hy.1, hy.2.le⟩
    unfold sz at this
    rwa [vert_im] at this
  refine key.trans ?_
  simp only [hg]
  rw [div_self hs0.ne', Real.one_rpow]
  have h5 : 0 ≤ (y₀ / s) ^ θ := by positivity
  have h6 : 0 ≤ M / θ := by positivity
  nlinarith

end CriticalFK.P201
