import CriticalFK.P620Plan
import Mathlib.Probability.Distributions.Beta
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! P778: evaluation of the explicit triple integral `P620.densityMoment`.
The perimeter is integrated first (a Gamma integral); the two areas are then
replaced by the total area `A` and the first area (a scaled Beta integral);
the window `[1,e]` has mass one for `dA/A`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P778

/-- The integrand of `densityMoment`, all factors together. -/
def F (C p l u v : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (C * l ^ (-5 : ℝ)) *
    ((Icc (1 : ℝ) (Real.exp 1)).indicator
        (fun A => ENNReal.ofReal ((l / Real.sqrt A) ^ p)) (u + v) *
        (ENNReal.ofReal u * S04.areaDensity 1 l u) *
        (ENNReal.ofReal v * S04.areaDensity 1 l v))

/-- What remains after the perimeter has been integrated out. -/
def G (C p u v : ℝ) : ℝ≥0∞ :=
  (Icc (1 : ℝ) (Real.exp 1)).indicator (fun A => ENNReal.ofReal
    (C / 2 * Real.Gamma (p / 2) * A ^ (-p) * (u ^ (p / 2 - 1) * v ^ (p / 2 - 1)))) (u + v)

theorem measurable_areaDensity (r : ℝ) :
    Measurable (fun x : ℝ × ℝ => S04.areaDensity r x.1 x.2) := by
  unfold S04.areaDensity
  exact Measurable.ite (measurableSet_lt measurable_const measurable_snd) (by fun_prop)
    measurable_const

theorem measurable_F (C p : ℝ) : Measurable (fun x : ℝ × ℝ × ℝ => F C p x.1 x.2.1 x.2.2) := by
  have h1 : Measurable (fun x : ℝ × ℝ × ℝ => S04.areaDensity 1 x.1 x.2.1) :=
    (measurable_areaDensity 1).comp (measurable_fst.prodMk measurable_snd.fst)
  have h2 : Measurable (fun x : ℝ × ℝ × ℝ => S04.areaDensity 1 x.1 x.2.2) :=
    (measurable_areaDensity 1).comp (measurable_fst.prodMk measurable_snd.snd)
  have h3 : Measurable (fun x : ℝ × ℝ × ℝ => (Icc (1 : ℝ) (Real.exp 1)).indicator
      (fun A => ENNReal.ofReal ((x.1 / Real.sqrt A) ^ p)) (x.2.1 + x.2.2)) := by
    simp only [indicator_apply]
    exact Measurable.ite (measurableSet_Icc.preimage (by fun_prop)) (by fun_prop) measurable_const
  unfold F
  fun_prop

theorem measurable_G (C p : ℝ) : Measurable (fun x : ℝ × ℝ => G C p x.1 x.2) := by
  unfold G
  simp only [indicator_apply]
  exact Measurable.ite (measurableSet_Icc.preimage (by fun_prop)) (by fun_prop) measurable_const

theorem F_eq {C p l u v : ℝ} (hC : 0 < C) (hl : 0 < l) (hu : 0 < u) (hv : 0 < v)
    (hA : u + v ∈ Icc (1 : ℝ) (Real.exp 1)) :
    F C p l u v = ENNReal.ofReal (C * (u + v) ^ (-(p / 2)) * (u⁻¹ * v⁻¹) *
      (l ^ (p - 1) * Real.exp (-(u⁻¹ + v⁻¹) * l ^ (2 : ℝ)))) := by
  have hs : 0 < u + v := by positivity
  have hr : 0 < Real.sqrt (u + v) := Real.sqrt_pos.2 hs
  have e1 : (l / Real.sqrt (u + v)) ^ p = l ^ p * (u + v) ^ (-(p / 2)) := by
    rw [Real.div_rpow hl.le hr.le, Real.sqrt_eq_rpow, ← Real.rpow_mul hs.le, Real.rpow_neg hs.le,
      div_eq_mul_inv]
    congr 3
    ring
  have e2 : Real.exp (-(l ^ 2) / u) * Real.exp (-(l ^ 2) / v) =
      Real.exp (-(u⁻¹ + v⁻¹) * l ^ (2 : ℝ)) := by
    rw [← Real.exp_add, Real.rpow_two]
    congr 1
    ring
  have e3 : l ^ (p - 1) = l ^ (-5 : ℝ) * l ^ p * (l ^ (2 : ℝ) * l ^ (2 : ℝ)) := by
    rw [← Real.rpow_add hl, ← Real.rpow_add hl, ← Real.rpow_add hl]
    congr 1
    ring
  have e4 : ∀ x : ℝ, 0 < x → x * x ^ (-1 - 1 : ℝ) = x⁻¹ := by
    intro x hx
    rw [← Real.rpow_neg_one x]
    nth_rewrite 1 [← Real.rpow_one x]
    rw [← Real.rpow_add hx]
    norm_num
  unfold F
  rw [indicator_of_mem hA]
  simp only [S04.areaDensity, hu, hv, ite_true, Real.Gamma_one, div_one, mul_one]
  rw [← ENNReal.ofReal_mul hu.le, ← ENNReal.ofReal_mul hv.le,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [e1, ← e2, e3, ← e4 u hu, ← e4 v hv]
  ring

/-- The perimeter integral. -/
theorem perimeter_integral {C p u v : ℝ} (hC : 0 < C) (hp : 0 < p) (hu : 0 < u) (hv : 0 < v) :
    ∫⁻ l in Ioi (0 : ℝ), F C p l u v = G C p u v := by
  by_cases hA : u + v ∈ Icc (1 : ℝ) (Real.exp 1)
  · have hs : 0 < u + v := by positivity
    have hb : 0 < u⁻¹ + v⁻¹ := by positivity
    have hG := Real.Gamma_pos_of_pos (half_pos hp)
    rw [setLIntegral_congr_fun measurableSet_Ioi (fun l hl => F_eq hC hl hu hv hA)]
    have hi := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := p - 1) (b := u⁻¹ + v⁻¹)
      two_pos (by linarith) hb
    rw [show (p - 1 + 1) / 2 = p / 2 by ring, show -(p - 1 + 1) / 2 = -(p / 2) by ring] at hi
    have hI : 0 < ∫ x in Ioi (0 : ℝ), x ^ (p - 1) * Real.exp (-(u⁻¹ + v⁻¹) * x ^ (2 : ℝ)) := by
      rw [hi]
      positivity
    have hint := (not_imp_comm.1 integral_undef hI.ne').const_mul
      (C * (u + v) ^ (-(p / 2)) * (u⁻¹ * v⁻¹))
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun l hl => by
        have := Real.rpow_pos_of_pos (show 0 < l from hl) (p - 1)
        positivity)), integral_const_mul, hi, G, indicator_of_mem hA]
    congr 1
    have e1 : u⁻¹ + v⁻¹ = (u + v) * (u * v)⁻¹ := by field_simp; ring
    have e2 : (u⁻¹ + v⁻¹) ^ (-(p / 2)) = (u + v) ^ (-(p / 2)) * (u ^ (p / 2) * v ^ (p / 2)) := by
      rw [e1, Real.mul_rpow hs.le (by positivity), Real.inv_rpow (by positivity),
        ← Real.rpow_neg (by positivity), neg_neg, Real.mul_rpow hu.le hv.le]
    have e3 : (u + v) ^ (-p) = (u + v) ^ (-(p / 2)) * (u + v) ^ (-(p / 2)) := by
      rw [← Real.rpow_add hs]
      congr 1
      ring
    rw [e2, e3, Real.rpow_sub_one hu.ne', Real.rpow_sub_one hv.ne']
    ring
  · simp [F, G, indicator_of_notMem hA]

/-- The Beta integral on `(0,A)`. -/
theorem beta_scaled {q A : ℝ} (hq : 0 < q) (hA : 0 < A) :
    ∫⁻ u in Ioo 0 A, ENNReal.ofReal (u ^ (q - 1) * (A - u) ^ (q - 1)) =
      ENNReal.ofReal (A ^ (2 * q - 1) * ProbabilityTheory.beta q q) := by
  have him : (fun w : ℝ => A * w) '' Ioo 0 1 = Ioo 0 A := by
    ext x
    constructor
    · rintro ⟨w, ⟨h0, h1⟩, rfl⟩
      exact ⟨mul_pos hA h0, by nlinarith⟩
    · rintro ⟨h0, h1⟩
      exact ⟨x / A, ⟨div_pos h0 hA, (div_lt_one hA).2 h1⟩, mul_div_cancel₀ x hA.ne'⟩
  have hB := ProbabilityTheory.beta_pos hq hq
  have hb := ProbabilityTheory.lintegral_betaPDF_eq_one hq hq
  rw [ProbabilityTheory.lintegral_betaPDF] at hb
  rw [← him, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (f' := fun _ => A) (fun x _ => by simpa using ((hasDerivAt_id x).const_mul A).hasDerivWithinAt)
    (fun x _ y _ h => mul_left_cancel₀ hA.ne' h)]
  rw [← mul_one (ENNReal.ofReal (A ^ (2 * q - 1) * _)), ← hb,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioo fun w hw => ?_
  have hw1 : 0 < 1 - w := by linarith [hw.2]
  have e : A ^ (2 * q - 1) = A * (A ^ (q - 1) * A ^ (q - 1)) := by
    nth_rewrite 2 [← Real.rpow_one A]
    rw [← Real.rpow_add hA, ← Real.rpow_add hA]
    congr 1
    ring
  rw [abs_of_pos hA, ← ENNReal.ofReal_mul hA.le, ← ENNReal.ofReal_mul (by positivity),
    show A - A * w = A * (1 - w) by ring, Real.mul_rpow hA.le hw.1.le,
    Real.mul_rpow hA.le hw1.le, e]
  congr 1
  field_simp

/-- From the two areas to the total area and the first one. -/
theorem total_area (C p : ℝ) :
    ∫⁻ u in Ioi (0 : ℝ), ∫⁻ v in Ioi (0 : ℝ), G C p u v =
      ∫⁻ A : ℝ, ∫⁻ u in Ioo 0 A, G C p u (A - u) := by
  have hm : Measurable (fun x : ℝ × ℝ => (Ioo 0 x.2).indicator (fun u => G C p u (x.2 - u)) x.1) := by
    simp only [indicator_apply]
    refine Measurable.ite ?_ ?_ measurable_const
    · exact (measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_lt measurable_fst measurable_snd)
    · exact (measurable_G C p).comp (measurable_fst.prodMk (measurable_snd.sub measurable_fst))
  calc _ = ∫⁻ u : ℝ, ∫⁻ A : ℝ, (Ioo 0 A).indicator (fun u => G C p u (A - u)) u := by
        rw [← lintegral_indicator measurableSet_Ioi]
        refine lintegral_congr fun u => ?_
        by_cases hu : 0 < u
        · rw [indicator_of_mem (show u ∈ Ioi (0 : ℝ) from hu), ← lintegral_indicator measurableSet_Ioi,
            ← lintegral_sub_right_eq_self _ u]
          refine lintegral_congr fun A => ?_
          simp [indicator_apply, hu]
        · rw [indicator_of_notMem (show u ∉ Ioi (0 : ℝ) from hu)]
          simp [hu]
    _ = ∫⁻ A : ℝ, ∫⁻ u : ℝ, (Ioo 0 A).indicator (fun u => G C p u (A - u)) u :=
        lintegral_lintegral_swap hm.aemeasurable
    _ = _ := lintegral_congr fun A => lintegral_indicator measurableSet_Ioo _

/-- The area window has mass one for `dA/A`. -/
theorem window_mass : ∫⁻ A in Icc (1 : ℝ) (Real.exp 1), ENNReal.ofReal A⁻¹ = 1 := by
  have h1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hint : IntegrableOn (fun A : ℝ => A⁻¹) (Icc 1 (Real.exp 1)) :=
    (continuousOn_inv₀.mono fun x hx => by
      have : (1 : ℝ) ≤ x := hx.1
      simp only [mem_compl_iff, mem_singleton_iff]
      linarith).integrableOn_compact isCompact_Icc
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ fun x hx =>
      inv_nonneg.2 (zero_le_one.trans hx.1))), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le h1, integral_inv_of_pos one_pos (Real.exp_pos 1)]
  simp

theorem fixed_total {C p : ℝ} (hC : 0 < C) (hp : 0 < p) (A : ℝ) :
    ∫⁻ u in Ioo 0 A, G C p u (A - u) = (Icc (1 : ℝ) (Real.exp 1)).indicator
      (fun A => ENNReal.ofReal (P620.gammaMoment C p) * ENNReal.ofReal A⁻¹) A := by
  by_cases hA : A ∈ Icc (1 : ℝ) (Real.exp 1)
  · have hA0 : 0 < A := zero_lt_one.trans_le hA.1
    have hG := Real.Gamma_pos_of_pos (half_pos hp)
    have hG2 := Real.Gamma_pos_of_pos hp
    have hc : 0 ≤ C / 2 * Real.Gamma (p / 2) * A ^ (-p) := by positivity
    have hg : 0 ≤ P620.gammaMoment C p := by unfold P620.gammaMoment; positivity
    simp only [G, add_sub_cancel, indicator_of_mem hA, ENNReal.ofReal_mul hc]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, beta_scaled (half_pos hp) hA0,
      ← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_mul hg]
    congr 1
    have e : A ^ (-p) * A ^ (2 * (p / 2) - 1) = A⁻¹ := by
      rw [← Real.rpow_add hA0, ← Real.rpow_neg_one]
      congr 1
      ring
    rw [← e, P620.gammaMoment, ProbabilityTheory.beta, add_halves]
    ring
  · simp only [G, add_sub_cancel, indicator_of_notMem hA, lintegral_zero]

/-- Tonelli: the perimeter may be integrated first. -/
theorem perimeter_first (C p : ℝ) : P620.densityMoment C p =
    ∫⁻ u in Ioi (0 : ℝ), ∫⁻ v in Ioi (0 : ℝ), ∫⁻ l in Ioi (0 : ℝ), F C p l u v := by
  have hF := measurable_F C p
  have h1 : P620.densityMoment C p =
      ∫⁻ l in Ioi (0 : ℝ), ∫⁻ u in Ioi (0 : ℝ), ∫⁻ v in Ioi (0 : ℝ), F C p l u v := by
    unfold P620.densityMoment F
    refine lintegral_congr fun l => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_congr fun u => (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
  have h2 : Measurable (fun x : ℝ × ℝ => ∫⁻ v in Ioi (0 : ℝ), F C p x.1 x.2 v) :=
    Measurable.lintegral_prod_right' (f := fun y : (ℝ × ℝ) × ℝ => F C p y.1.1 y.1.2 y.2)
      (hF.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)))
  rw [h1, lintegral_lintegral_swap h2.aemeasurable]
  refine lintegral_congr fun u => lintegral_lintegral_swap ?_
  exact (hF.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))).aemeasurable

/-- The seventh piece of the plan P620. -/
theorem Gap7_of : P620.Gap7 := by
  intro C p hC hp
  rw [perimeter_first]
  calc _ = ∫⁻ u in Ioi (0 : ℝ), ∫⁻ v in Ioi (0 : ℝ), G C p u v :=
        setLIntegral_congr_fun measurableSet_Ioi fun u hu =>
          setLIntegral_congr_fun measurableSet_Ioi fun v hv => perimeter_integral hC hp hu hv
    _ = ENNReal.ofReal (P620.gammaMoment C p) := by
        rw [total_area, lintegral_congr (fixed_total hC hp), lintegral_indicator measurableSet_Icc,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, window_mass, mul_one]

end CriticalFK.P778
