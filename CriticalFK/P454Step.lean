import CriticalFK.P454Mix
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! P454, step 5: exponential times. The step law has on `y > 0` the density `∫_0^∞ e^{-xy} λx/(π(λ²+x²)) dx`. -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal MeasureTheory
namespace CriticalFK.P454
open P185 P34

lemma lexp {c : ℝ} (hc : 0 < c) : ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(c * x))) = ENNReal.ofReal c⁻¹ := by
  rw [← ofReal_integral_eq_lintegral_ofReal (by
    have h : IntegrableOn (fun x : ℝ => Real.exp (-(c * x))) (Ioi 0) := by
      simpa only [neg_mul] using integrableOn_exp_mul_Ioi (a := -c) (by linarith) 0
    exact h) (ae_of_all _ fun x => (Real.exp_pos _).le)]
  congr 1
  have := integral_exp_mul_Ioi (a := -c) (by linarith) 0
  simp only [neg_mul, mul_zero, Real.exp_zero] at this
  rw [this]; field_simp

lemma lscale {c : ℝ} (hc : 0 < c) (g : ℝ → ℝ≥0∞) :
    ∫⁻ x in Ioi (0 : ℝ), g x = ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal c * g (c * x) := by
  have hi : (fun x : ℝ => c * x) '' Ioi 0 = Ioi 0 := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩; exact mul_pos hc hx
    · intro hy
      have hy : 0 < y := hy
      exact ⟨y / c, div_pos hy hc, by field_simp⟩
  conv_lhs => rw [← hi]
  rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi (f' := fun _ => c)
    (fun x _ => by simpa using ((hasDerivAt_id x).const_mul c).hasDerivWithinAt)
    (fun x _ y _ h => mul_left_cancel₀ hc.ne' h)]
  simp only [abs_of_pos hc]

lemma ltrans (m : ℝ) (g : ℝ → ℝ≥0∞) : ∫⁻ x in Ioi m, g x = ∫⁻ x in Ioi (0 : ℝ), g (m + x) := by
  have hi : (fun x : ℝ => m + x) '' Ioi 0 = Ioi m := by simp
  rw [← hi, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi (f' := fun _ => 1)
    (fun x _ => by simpa using ((hasDerivAt_id x).const_add m).hasDerivWithinAt) (fun x _ y _ h => add_left_cancel h)]
  simp

/-- The exponential law with rate `l`. -/
def expLaw (l : ℝ) : Measure ℝ := (volume.restrict (Ioi 0)).withDensity fun x => ENNReal.ofReal (l * Real.exp (-(l * x)))

lemma expLaw_lint (l : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂expLaw l = ∫⁻ x in Ioi 0, ENNReal.ofReal (l * Real.exp (-(l * x))) * f x := by
  rw [expLaw, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf]; rfl

lemma expLaw_lap {l s : ℝ} (hl : 0 < l) (hs : 0 ≤ s) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (-s * x)) ∂expLaw l = ENNReal.ofReal (l / (l + s)) := by
  rw [expLaw_lint l (by fun_prop)]
  have : ∀ x : ℝ, ENNReal.ofReal (l * Real.exp (-(l * x))) * ENNReal.ofReal (Real.exp (-s * x)) =
      ENNReal.ofReal l * ENNReal.ofReal (Real.exp (-((l + s) * x))) := by
    intro x
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hl.le, mul_assoc, ← Real.exp_add]
    congr 3; ring
  simp only [this]
  rw [lintegral_const_mul _ (by fun_prop), lexp (by linarith), ← ENNReal.ofReal_mul hl.le]
  rfl

lemma expLaw_prob {l : ℝ} (hl : 0 < l) : IsProbabilityMeasure (expLaw l) := by
  constructor
  have := expLaw_lap hl le_rfl
  simpa [hl.ne'] using this

lemma expLaw_pos (l : ℝ) : ∀ᵐ x ∂expLaw l, 0 < x :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)

lemma expLaw_gen {l s : ℝ} (hl : 0 < l) (hs : 0 ≤ s) : gen (expLaw l) s = l / (l + s) := by
  rw [gen, lap, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => (Real.exp_pos _).le) (by fun_prop),
    expLaw_lap hl hs, ENNReal.toReal_ofReal (by positivity)]

/-- Density in the frequency `x`. -/
def R (l x : ℝ) : ℝ := l * x / (Real.pi * (l ^ 2 + x ^ 2))

lemma R_nonneg {l x : ℝ} (hl : 0 < l) (hx : 0 ≤ x) : 0 ≤ R l x := by unfold R; positivity

lemma R_meas (l : ℝ) : Measurable (R l) := by unfold R; fun_prop

theorem step_lint {l : ℝ} (hl : 0 < l) {f : ℝ → ℝ≥0∞} (hf : Measurable f) (hf0 : ∀ y ≤ 0, f y = 0) :
    ∫⁻ y, f y ∂mix (expLaw l) =
      ∫⁻ y in Ioi 0, f y * ∫⁻ x in Ioi 0, ENNReal.ofReal (R l x) * ENNReal.ofReal (Real.exp (-(x * y))) := by
  have := expLaw_prob hl
  have hfm : Measurable fun p : ℝ × ℝ => f (p.1 * p.2) := hf.comp (by fun_prop)
  have s1 : ∫⁻ y, f y ∂mix (expLaw l) = ∫⁻ t, ∫⁻ u, f (t * u) ∂W ∂expLaw l := by
    rw [mix, lintegral_map hf (by fun_prop), lintegral_prod _ hfm.aemeasurable]
    refine lintegral_congr_ae ((expLaw_pos l).mono fun t ht => ?_)
    dsimp only
    rw [W, ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun u => ?_
    by_cases hu : u ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem hu]
    · rw [indicator_of_notMem hu, hf0]
      exact mul_nonpos_of_nonneg_of_nonpos ht.le (not_lt.1 hu)
  have s2 : ∫⁻ y, f y ∂mix (expLaw l) = ∫⁻ u, ∫⁻ t, f (t * u) ∂expLaw l ∂W := by
    rw [s1]; exact lintegral_lintegral_swap hfm.aemeasurable
  have s3 : ∀ᵐ u ∂W, ∫⁻ t, f (t * u) ∂expLaw l =
      ∫⁻ y in Ioi 0, ENNReal.ofReal (u⁻¹ * (l * Real.exp (-(l * (u⁻¹ * y))))) * f y := by
    filter_upwards [W_pos] with u hu
    rw [expLaw_lint l (f := fun t => f (t * u)) (hf.comp (measurable_id.mul_const u)), lscale (inv_pos.2 hu)]
    refine lintegral_congr fun y => ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.2 hu).le]
    congr 2
    field_simp
  have hG : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (p.1 * (l * Real.exp (-(l * (p.1 * p.2))))) * f p.2 := by
    fun_prop
  have s4 : ∫⁻ y, f y ∂mix (expLaw l) =
      ∫⁻ u, (∫⁻ y in Ioi 0, ENNReal.ofReal (u * (l * Real.exp (-(l * (u * y))))) * f y) ∂W := by
    rw [s2, lintegral_congr_ae s3]
    let G : ℝ → ℝ≥0∞ := fun u => ∫⁻ y in Ioi 0, ENNReal.ofReal (u * (l * Real.exp (-(l * (u * y))))) * f y
    have hGm : Measurable G := hG.lintegral_prod_right (ν := volume.restrict (Ioi 0))
    calc ∫⁻ u, G u⁻¹ ∂W = ∫⁻ u, G u ∂(W.map fun u => u⁻¹) := (lintegral_map hGm measurable_inv).symm
      _ = ∫⁻ u, G u ∂W := by rw [W_inv]
  rw [s4, lintegral_lintegral_swap hG.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
  rw [lintegral_mul_const _ (by fun_prop), mul_comm]
  congr 1
  rw [W_lint (by fun_prop), lscale (inv_pos.2 hl)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx : 0 < x := hx
  rw [← ENNReal.ofReal_mul (wd_pos _).le, ← ENNReal.ofReal_mul (inv_pos.2 hl).le, ← ENNReal.ofReal_mul (R_nonneg hl hx.le)]
  congr 1
  have e : l * (l⁻¹ * x * y) = x * y := by field_simp
  rw [e]
  unfold wd R
  field_simp

end CriticalFK.P454
