import CriticalFK.P603Slab
import MoT.S24N8A

/-! P603, integrals over the circle: periodicity, rotations, the double angle, polar coordinates of the half ring. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Real
namespace CriticalFK.P603
open MoT CriticalFK.S49

variable {g : ℂ → ℝ≥0∞}

theorem E_real (x : ℝ) : E x = Complex.exp (x * Complex.I) := by unfold E; rw [mul_comm]
theorem E_add (x y : ℝ) : E ((x + y : ℝ) : ℂ) = E x * E y := by unfold E; rw [← Complex.exp_add]; push_cast; ring_nf
theorem E_two (x : ℝ) : E ((x + 2 * π : ℝ) : ℂ) = E x := by
  rw [E_real, E_real]; push_cast; rw [add_mul]; exact Complex.exp_periodic _
theorem measurable_Er : Measurable fun x : ℝ => E x := (continuous_E.comp Complex.continuous_ofReal).measurable

/-- The integral over the circle. -/
def circ (g : ℂ → ℝ≥0∞) : ℝ≥0∞ := ∫⁻ x in Jc, g (E x)

/-- The integral of a periodic function over any period. -/
theorem period {f : ℝ → ℝ≥0∞} (hf : Function.Periodic f (2 * π)) (a b : ℝ) :
    ∫⁻ x in Ioo a (a + 2 * π), f x = ∫⁻ x in Ioo b (b + 2 * π), f x := by
  have h := fun c => isAddFundamentalDomain_Ioc Real.two_pi_pos c
  rw [setLIntegral_congr Ioo_ae_eq_Ioc, setLIntegral_congr Ioo_ae_eq_Ioc]
  exact (h a).setLIntegral_eq (h b) f fun z x => by
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 z.2
    show f ((z : ℝ) + x) = f x
    rw [← hn, add_comm]
    exact hf.zsmul n x

theorem per_E (g : ℂ → ℝ≥0∞) : Function.Periodic (fun x : ℝ => g (E x)) (2 * π) := fun x => by
  show g (E ((x + 2 * π : ℝ) : ℂ)) = _
  rw [E_two]

theorem circ_eq (g : ℂ → ℝ≥0∞) (a : ℝ) : ∫⁻ x in Ioo a (a + 2 * π), g (E x) = circ g := by
  rw [period (per_E g) a (-π)]
  unfold circ Jc
  rw [show -π + 2 * π = π by ring]

theorem circ_std (g : ℂ → ℝ≥0∞) : ∫⁻ x in Ioo 0 (2 * π), g (E x) = circ g := by
  have := circ_eq g 0; rwa [zero_add] at this

theorem shift_set (f : ℝ → ℝ≥0∞) (a b t : ℝ) : ∫⁻ x in Ioo a b, f (t + x) = ∫⁻ x in Ioo (t + a) (t + b), f x := by
  rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
  refine Eq.trans ?_ (lintegral_add_left_eq_self (fun x => (Ioo (t + a) (t + b)).indicator f x) t)
  refine lintegral_congr fun x => ?_
  simp only [indicator, mem_Ioo, add_lt_add_iff_left]

/-- Rotations. -/
theorem circ_rot (g : ℂ → ℝ≥0∞) (t : ℝ) : circ (fun z => g (E t * z)) = circ g := by
  rw [← circ_eq g (t + -π)]
  unfold circ Jc
  simp only [← E_add]
  rw [shift_set (fun x => g (E x)), show t + π = t + -π + 2 * π by ring]

theorem neg_set (f : ℝ → ℝ≥0∞) (a b : ℝ) : ∫⁻ x in Ioo a b, f (-x) = ∫⁻ x in Ioo (-b) (-a), f x := by
  rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo, ← lintegral_neg_eq_self]
  refine lintegral_congr fun x => ?_
  have : -x ∈ Ioo a b ↔ x ∈ Ioo (-b) (-a) := by simp only [mem_Ioo]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  by_cases h : x ∈ Ioo (-b) (-a)
  · rw [indicator_of_mem h, indicator_of_mem (this.2 h), neg_neg]
  · rw [indicator_of_notMem h, indicator_of_notMem fun h1 => h (this.1 h1)]

/-- The reflection. -/
theorem circ_neg (g : ℂ → ℝ≥0∞) : ∫⁻ x in Ioo 0 (2 * π), g (E ((-x : ℝ) : ℂ)) = circ g := by
  rw [neg_set (fun x => g (E x)), ← circ_eq g (-(2 * π)), neg_zero, show -(2 * π) + 2 * π = 0 by ring]

/-- The double angle. -/
theorem circ_double (g : ℂ → ℝ≥0∞) :
    ∫⁻ x in Ioo 0 π, g (E ((-(2 * x) : ℝ) : ℂ)) = ENNReal.ofReal (1 / 2) * circ g := by
  rw [← circ_neg g]
  have h := lintegral_image_eq_lintegral_abs_deriv_mul (s := Ioo 0 π) measurableSet_Ioo (f := fun x : ℝ => 2 * x) (f' := fun _ => 2)
    (fun x _ => by simpa using ((hasDerivAt_id x).const_mul (2 : ℝ)).hasDerivWithinAt) (fun x _ y _ h => by simpa using h)
    (fun x => g (E ((-x : ℝ) : ℂ)))
  have hi : (fun x : ℝ => 2 * x) '' Ioo 0 π = Ioo 0 (2 * π) := by
    rw [image_mul_left_Ioo two_pos]; simp
  rw [hi] at h
  rw [h, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun x => ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

theorem unit_mass' : ∫⁻ x in Ico 1 (Real.exp 1), ENNReal.ofReal (Real.exp (-Real.log x)) = 1 := S24N8A.unit_mass

/-- Polar coordinates in the half ring. -/
theorem polar_ring {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ w in {w : ℂ | 0 < w.im ∧ 1 ≤ ‖w‖ ∧ ‖w‖ < Real.exp 1}, ENNReal.ofReal (Real.exp (-2 * Real.log ‖w‖)) * f (star w / w) =
      ENNReal.ofReal (1 / 2) * circ f := by
  set S : Set ℂ := {w : ℂ | 0 < w.im ∧ 1 ≤ ‖w‖ ∧ ‖w‖ < Real.exp 1} with hS
  have mS : MeasurableSet S := (measurableSet_lt measurable_const Complex.measurable_im).inter
    ((measurableSet_le measurable_const measurable_norm).inter (measurableSet_lt measurable_norm measurable_const))
  rw [← lintegral_indicator mS, ← Complex.lintegral_comp_polarCoord_symm, ← circ_double f]
  have hI : ∫⁻ r in Ico 1 (Real.exp 1), ENNReal.ofReal r⁻¹ = 1 := by
    have h := unit_mass'
    rw [← h]
    refine setLIntegral_congr_fun measurableSet_Ico fun x hx => ?_
    rw [Real.exp_neg, Real.exp_log (lt_of_lt_of_le one_pos hx.1)]
  have mD : MeasurableSet (Ico 1 (Real.exp 1) ×ˢ Ioo 0 π) := measurableSet_Ico.prod measurableSet_Ioo
  have hsub : Ico 1 (Real.exp 1) ×ˢ Ioo 0 π ⊆ polarCoord.target := fun p hp => by
    refine ⟨lt_of_lt_of_le one_pos hp.1.1, ?_, hp.2.2⟩
    have := hp.2.1; have := Real.pi_pos; linarith
  have e : ∀ p ∈ polarCoord.target, ENNReal.ofReal p.1 • S.indicator (fun w => ENNReal.ofReal (Real.exp (-2 * Real.log ‖w‖)) * f (star w / w)) (Complex.polarCoord.symm p) =
      (Ico 1 (Real.exp 1) ×ˢ Ioo 0 π).indicator (fun p : ℝ × ℝ => ENNReal.ofReal p.1⁻¹ * f (E ((-(2 * p.2) : ℝ) : ℂ))) p := fun p hp => by
    have hr : 0 < p.1 := hp.1
    have hθ : p.2 ∈ Ioo (-π) π := hp.2
    have hw : Complex.polarCoord.symm p = p.1 * Complex.exp (p.2 * Complex.I) := by
      rw [Complex.polarCoord_symm_apply, Complex.exp_mul_I]; push_cast; rfl
    have hn : ‖Complex.polarCoord.symm p‖ = p.1 := by
      rw [hw, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]
    have him : (Complex.polarCoord.symm p).im = p.1 * Real.sin p.2 := by
      rw [hw, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
    have hiff : Complex.polarCoord.symm p ∈ S ↔ p ∈ Ico 1 (Real.exp 1) ×ˢ Ioo 0 π := by
      show (0 < (Complex.polarCoord.symm p).im ∧ 1 ≤ ‖Complex.polarCoord.symm p‖ ∧ ‖Complex.polarCoord.symm p‖ < Real.exp 1) ↔ _
      rw [hn, him, mul_pos_iff_of_pos_left hr, mem_prod]
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨⟨h2, h3⟩, ?_, hθ.2⟩
        by_contra h4
        exact absurd h1 (not_lt.2 (Real.sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.1 h4) hθ.1.le))
      · rintro ⟨h1, h2⟩
        exact ⟨Real.sin_pos_of_pos_of_lt_pi h2.1 h2.2, h1.1, h1.2⟩
    by_cases h : p ∈ Ico 1 (Real.exp 1) ×ˢ Ioo 0 π
    · rw [indicator_of_mem h, indicator_of_mem (hiff.2 h), hn, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul hr.le]
      congr 2
      · rw [show -2 * Real.log p.1 = -(Real.log p.1 + Real.log p.1) by ring, Real.exp_neg, Real.exp_add, Real.exp_log hr]
        field_simp
      · rw [hw, E_real, star_mul', show star (p.1 : ℂ) = p.1 from Complex.conj_ofReal _,
          mul_div_mul_left _ _ (Complex.ofReal_ne_zero.2 hr.ne'), show star (Complex.exp (p.2 * Complex.I)) = Complex.exp (-(p.2 * Complex.I)) from ?_,
          ← Complex.exp_sub]
        · congr 1; push_cast; ring
        · rw [show star (Complex.exp (p.2 * Complex.I)) = (starRingEnd ℂ) (Complex.exp (p.2 * Complex.I)) from rfl, ← Complex.exp_conj]
          congr 1; simp
    · rw [indicator_of_notMem h, indicator_of_notMem fun h1 => h (hiff.1 h1), smul_zero]
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet e, setLIntegral_indicator mD, inter_eq_left.2 hsub, Measure.volume_eq_prod,
    ← Measure.prod_restrict]
  have mf : Measurable fun x : ℝ => f (E ((-(2 * x) : ℝ) : ℂ)) := hf.comp (measurable_Er.comp (by fun_prop))
  rw [lintegral_prod_mul (f := fun r : ℝ => ENNReal.ofReal r⁻¹) (g := fun x : ℝ => f (E ((-(2 * x) : ℝ) : ℂ))) (by fun_prop) mf.aemeasurable, hI, one_mul]

end CriticalFK.P603
