import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Convex.Star
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.PathConnected

/-! P618: the exit time of `(-π, π)`, read from its exponential moments near 0. A probability measure on the half-line
with `E exp(t² T / 2) = 1 / cos (π t)` for small `t` is unique, `E exp(- a T) = 1 / cosh (π √(2a))`, `E T = π²`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace CriticalFK.P618

/-- The exponential moments which characterize the exit time. -/
structure ExitLaw (τ : Measure ℝ) : Prop where
  prob : IsProbabilityMeasure τ
  nonneg : ∀ᵐ x ∂τ, 0 ≤ x
  mom : ∀ t : ℝ, |t| < 1 / 3 → ∫⁻ x, ENNReal.ofReal (Real.exp (t ^ 2 / 2 * x)) ∂τ = ENNReal.ofReal (1 / Real.cos (Real.pi * t))

namespace ExitLaw
variable {τ : Measure ℝ} (h : ExitLaw τ)
include h

theorem int_exp {b : ℝ} (hb : b ≤ 1 / 32) : Integrable (fun x => Real.exp (b * id x)) τ := by
  have := h.prob
  have h1 : Integrable (fun x => Real.exp (1 / 32 * x)) τ := by
    refine ⟨(by fun_prop : Measurable fun x : ℝ => Real.exp (1 / 32 * x)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => (Real.exp_pos _).le)]
    have := h.mom (1 / 4) (by rw [abs_of_pos] <;> norm_num)
    norm_num at this ⊢
    rw [this]; exact ENNReal.ofReal_lt_top
  refine h1.mono' (by fun_prop : Measurable fun x : ℝ => Real.exp (b * id x)).aestronglyMeasurable ?_
  filter_upwards [h.nonneg] with x hx
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hb hx)

theorem mem_int {b : ℝ} (hb : b < 1 / 32) : b ∈ interior (integrableExpSet id τ) :=
  mem_interior.2 ⟨Iio (1 / 32), fun _ hx => h.int_exp (le_of_lt hx), isOpen_Iio, hb⟩

theorem mgf_eq {t : ℝ} (ht : |t| < 1 / 4) : mgf id τ (t ^ 2 / 2) = 1 / Real.cos (Real.pi * t) := by
  have h1 := h.mom t (ht.trans (by norm_num))
  have hb : t ^ 2 / 2 ≤ 1 / 32 := by nlinarith [abs_nonneg t, sq_abs t]
  have h2 := ofReal_integral_eq_lintegral_ofReal (h.int_exp hb) (ae_of_all _ fun x => (Real.exp_pos _).le)
  have hc : 0 < Real.cos (Real.pi * t) := by
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩ <;> nlinarith [Real.pi_pos, abs_lt.1 ht]
  have h3 : ENNReal.ofReal (mgf id τ (t ^ 2 / 2)) = ENNReal.ofReal (1 / Real.cos (Real.pi * t)) := h2.trans h1
  exact (ENNReal.ofReal_eq_ofReal_iff mgf_nonneg (by positivity)).1 h3

/-- **Analytic continuation.** -/
theorem complex_eq {z : ℂ} (hz : (z ^ 2 / 2).re < 1 / 32) :
    complexMGF id τ (z ^ 2 / 2) * Complex.cos (Real.pi * z) = 1 := by
  set S : Set ℂ := {z | (z ^ 2 / 2).re < 1 / 32} with hS
  have hSo : IsOpen S := isOpen_lt (by fun_prop) continuous_const
  have hSc : IsPreconnected S := by
    have hs : StarConvex ℝ (0 : ℂ) S := by
      intro w hw a b ha hb hab
      show ((a • (0 : ℂ) + b • w) ^ 2 / 2).re < 1 / 32
      have e : (a • (0 : ℂ) + b • w) ^ 2 / 2 = ((b ^ 2 : ℝ) : ℂ) * (w ^ 2 / 2) := by
        rw [smul_zero, zero_add, Complex.real_smul]; push_cast; ring
      rw [e, Complex.re_ofReal_mul]
      have hw' : (w ^ 2 / 2).re < 1 / 32 := hw
      have hb1 : b ≤ 1 := by linarith
      have hb2 : b ^ 2 ≤ 1 := by nlinarith
      rcases le_total (w ^ 2 / 2).re 0 with h0 | h0
      · exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg b) h0).trans_lt (by norm_num)
      · exact (mul_le_of_le_one_left h0 hb2).trans_lt hw'
    exact (hs.isPathConnected (by simp [hS])).isConnected.isPreconnected
  have hF : AnalyticOnNhd ℂ (fun z => complexMGF id τ (z ^ 2 / 2) * Complex.cos (Real.pi * z)) S := by
    intro w hw
    have h1 : AnalyticAt ℂ (complexMGF id τ) (w ^ 2 / 2) := analyticAt_complexMGF (h.mem_int hw)
    have h2 : AnalyticAt ℂ (fun z : ℂ => z ^ 2 / 2) w := by fun_prop
    have h3 : AnalyticAt ℂ (fun z : ℂ => Complex.cos (Real.pi * z)) w := by fun_prop
    exact (AnalyticAt.comp (g := complexMGF id τ) (f := fun z : ℂ => z ^ 2 / 2) h1 h2).mul h3
  refine hF.eqOn_of_preconnected_of_frequently_eq (g := fun _ => 1) analyticOnNhd_const hSc
    (z₀ := 0) (by simp [hS]) ?_ hz
  have hseq : Tendsto (fun n : ℕ => (((1 / ((n : ℝ) + 5) : ℝ)) : ℂ)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
    · rw [← Complex.ofReal_zero]
      refine (Complex.continuous_ofReal.tendsto 0).comp ?_
      have := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 5)
      refine this.congr fun n => ?_
      simp
    · have : (0 : ℝ) < 1 / ((n : ℝ) + 5) := by positivity
      exact Complex.ofReal_ne_zero.2 this.ne'
  refine hseq.frequently (Frequently.of_forall fun n => ?_)
  set t : ℝ := 1 / ((n : ℝ) + 5) with ht
  have ht0 : 0 < t := by positivity
  have ht1 : |t| < 1 / 4 := by
    rw [abs_of_pos ht0, ht]
    exact one_div_lt_one_div_of_lt (by norm_num) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hc : 0 < Real.cos (Real.pi * t) := by
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩ <;> nlinarith [Real.pi_pos, abs_lt.1 ht1]
  have e : ((t : ℂ) ^ 2 / 2) = ((t ^ 2 / 2 : ℝ) : ℂ) := by push_cast; ring
  show complexMGF id τ ((t : ℂ) ^ 2 / 2) * Complex.cos (Real.pi * (t : ℂ)) = 1
  rw [e, complexMGF_ofReal, h.mgf_eq ht1, ← Complex.ofReal_mul, ← Complex.ofReal_cos, ← Complex.ofReal_mul,
    one_div, inv_mul_cancel₀ hc.ne', Complex.ofReal_one]

/-- **Laplace transform.** -/
theorem laplace {a : ℝ} (ha : 0 ≤ a) : ∫⁻ x, ENNReal.ofReal (Real.exp (-a * x)) ∂τ =
    ENNReal.ofReal (1 / Real.cosh (Real.pi * Real.sqrt (2 * a))) := by
  have e : ((Real.sqrt (2 * a) : ℂ) * Complex.I) ^ 2 / 2 = ((-a : ℝ) : ℂ) := by
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]; push_cast; ring
  have h1 := h.complex_eq (z := (Real.sqrt (2 * a) : ℂ) * Complex.I) (by
    rw [e, Complex.ofReal_re]; linarith)
  rw [e, complexMGF_ofReal, ← mul_assoc, Complex.cos_mul_I, ← Complex.ofReal_mul, ← Complex.ofReal_cosh,
    ← Complex.ofReal_mul, ← Complex.ofReal_one, Complex.ofReal_inj] at h1
  have h2 := ofReal_integral_eq_lintegral_ofReal (h.int_exp (b := -a) (by linarith))
    (ae_of_all _ fun x => (Real.exp_pos _).le)
  refine Eq.trans h2.symm ?_
  congr 1
  exact eq_one_div_of_mul_eq_one_left h1

/-- **Mean.** -/
theorem mean : ∫⁻ x, ENNReal.ofReal x ∂τ = ENNReal.ofReal (Real.pi ^ 2) := by
  have := h.prob
  have h0 : (0 : ℝ) ∈ interior (integrableExpSet id τ) := h.mem_int (by norm_num)
  have hd := hasDerivAt_mgf h0
  simp only [zero_mul, Real.exp_zero, mul_one, id] at hd
  have hi : Integrable (fun x : ℝ => x) τ := by
    have := integrable_pow_of_mem_interior_integrableExpSet h0 1
    simpa using this
  rw [← ofReal_integral_eq_lintegral_ofReal hi h.nonneg]
  congr 1
  have hs := hasDerivAt_iff_tendsto_slope_zero.1 hd
  have hseq : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 5))) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => by
      show (0 : ℝ) < _; positivity⟩
    have := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 5)
    exact this.congr fun n => by simp
  have hsq : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 5)) ^ 2 / 2) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => by
      show ¬ _ = (0 : ℝ); positivity⟩
    have := ((tendsto_nhdsWithin_iff.1 hseq).1.pow 2).div_const 2
    simpa using this
  have h3 := hs.comp hsq
  have h4 : Tendsto (fun t : ℝ => Real.pi ^ 2 * Real.sinc (Real.pi * t / 2) ^ 2 / Real.cos (Real.pi * t)) (𝓝[>] 0)
      (𝓝 (Real.pi ^ 2)) := by
    have hc : ContinuousAt (fun t : ℝ => Real.pi ^ 2 * Real.sinc (Real.pi * t / 2) ^ 2 / Real.cos (Real.pi * t)) 0 := by
      refine ContinuousAt.div ?_ (by fun_prop) (by simp)
      exact (((Real.continuous_sinc.comp (by fun_prop : Continuous fun t : ℝ => Real.pi * t / 2)).pow 2).const_mul
        (Real.pi ^ 2)).continuousAt
    have := hc.tendsto
    simp only [mul_zero, zero_div, Real.sinc_zero, one_pow, mul_one, Real.cos_zero, div_one] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique h3 ((h4.comp hseq).congr fun n => ?_)
  set t : ℝ := 1 / ((n : ℝ) + 5) with ht
  have ht0 : 0 < t := by positivity
  have ht1 : |t| < 1 / 4 := by
    rw [abs_of_pos ht0, ht]
    exact one_div_lt_one_div_of_lt (by norm_num) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hc : 0 < Real.cos (Real.pi * t) := by
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩ <;> nlinarith [Real.pi_pos, abs_lt.1 ht1]
  show Real.pi ^ 2 * Real.sinc (Real.pi * t / 2) ^ 2 / Real.cos (Real.pi * t) =
    (t ^ 2 / 2)⁻¹ • (mgf id τ (0 + t ^ 2 / 2) - mgf id τ 0)
  rw [zero_add, h.mgf_eq ht1, mgf_zero, smul_eq_mul, Real.sinc_of_ne_zero (by positivity)]
  have h5 : Real.cos (Real.pi * t) = 1 - 2 * Real.sin (Real.pi * t / 2) ^ 2 := by
    have := Real.cos_sq' (Real.pi * t / 2)
    have h6 := Real.cos_two_mul (Real.pi * t / 2)
    rw [show 2 * (Real.pi * t / 2) = Real.pi * t by ring] at h6
    rw [h6, this]; ring
  have hp := Real.pi_pos
  field_simp
  rw [h5]; ring

/-- No atom at 0. -/
theorem pos : ∀ᵐ x ∂τ, 0 < x := by
  have h1 : τ {0} = 0 := by
    have h2 : ∀ n : ℕ, τ {0} ≤ ENNReal.ofReal (1 / Real.cosh (Real.pi * Real.sqrt (2 * n))) := fun n => by
      rw [← h.laplace n.cast_nonneg]
      calc τ {0} = ∫⁻ x in {0}, ENNReal.ofReal (Real.exp (-(n : ℝ) * x)) ∂τ := by simp
        _ ≤ _ := setLIntegral_le_lintegral _ _
    have h3 : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / Real.cosh (Real.pi * Real.sqrt (2 * n)))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      refine ENNReal.tendsto_ofReal ?_
      simp only [one_div]
      refine tendsto_inv_atTop_zero.comp ?_
      refine Tendsto.comp (g := Real.cosh) (y := atTop) ?_ ?_
      · refine tendsto_atTop_mono (f := fun x => Real.exp x / 2) (fun x => ?_)
          (Real.tendsto_exp_atTop.atTop_div_const (by norm_num))
        rw [Real.cosh_eq]; linarith [Real.exp_pos (-x)]
      · refine Tendsto.const_mul_atTop Real.pi_pos (Real.tendsto_sqrt_atTop.comp ?_)
        exact Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
    exact le_zero_iff.1 (ge_of_tendsto' h3 h2)
  filter_upwards [h.nonneg, measure_eq_zero_iff_ae_notMem.1 h1] with x hx h0
  exact lt_of_le_of_ne hx fun e => h0 e.symm

/-- **Uniqueness.** -/
theorem unique {σ : Measure ℝ} (h' : ExitLaw σ) : τ = σ := by
  have := h.prob
  have := h'.prob
  refine Measure.ext_of_charFun (funext fun u => ?_)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (2 * ((u : ℂ) * Complex.I)) (n := 2) (by norm_num)
  have e : z ^ 2 / 2 = (u : ℂ) * Complex.I := by rw [hz]; ring
  have hr : (z ^ 2 / 2).re < 1 / 32 := by rw [e]; simp
  have h1 := h.complex_eq hr
  have h2 := h'.complex_eq hr
  have hc : Complex.cos (Real.pi * z) ≠ 0 := fun h0 => by rw [h0, mul_zero] at h1; exact zero_ne_one h1
  have h3 := mul_right_cancel₀ hc (h1.trans h2.symm)
  rw [e, complexMGF_id_mul_I, complexMGF_id_mul_I] at h3
  exact h3

end ExitLaw
#print axioms ExitLaw.mean
#print axioms ExitLaw.unique
#print axioms ExitLaw.pos
end CriticalFK.P618
