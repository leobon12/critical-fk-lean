import CriticalFK.P620Plan
import CriticalFK.P44CouplingPaths
import MoT.S04B1K
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! P774: `∫ E exp(-R_T) dT = 4`. By scaling `R_t` has the law of `√t |Z|`, `Z` standard Gaussian in `ℝ³`. For fixed `z ≠ 0`
`∫₀^∞ exp(-√t |z|) dt = 2/|z|² = ∫₀^∞ exp(-s|z|²/2) ds`, and `E exp(-s|Z|²/2) = (1+s)^{-3/2}` has the integral `2`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
namespace CriticalFK.P774
open S01 MoT

/-- Standard Gaussian law on `ℝ`. -/
abbrev g1 : Measure ℝ := gaussianReal 0 1
/-- Standard Gaussian law on `ℝ³`. -/
abbrev g3 : Measure (ℝ × ℝ × ℝ) := g1.prod (g1.prod g1)
/-- The square of the norm. -/
def nsq (z : ℝ × ℝ × ℝ) : ℝ := z.1 ^ 2 + (z.2.1 ^ 2 + z.2.2 ^ 2)

theorem nsq_nonneg (z : ℝ × ℝ × ℝ) : 0 ≤ nsq z := by unfold nsq; positivity
theorem measurable_nsq : Measurable nsq := by unfold nsq; fun_prop

theorem scale_one (t : ℝ≥0) : MeasurePreserving (fun x : ℝ => √(t : ℝ) * x) g1 (gaussianReal 0 t) := by
  refine ⟨by fun_prop, ?_⟩
  rw [gaussianReal_map_const_mul]
  congr 1
  · simp
  · ext; simp

theorem eval_one (t : ℝ≥0) : MeasurePreserving (fun w : HalfPath => w t) wiener (gaussianReal 0 t) :=
  ⟨S04L1.measurable_eval t, (isWiener_wiener.toIsPreBrownianReal.hasLaw_eval t).map_eq⟩

/-- One half at one time, in terms of the standard Gaussian vector. -/
theorem half_eq (t : ℝ≥0) : ∫⁻ v, ENNReal.ofReal (Real.exp (-condPos 1 0 v t)) ∂vectorWiener =
    ∫⁻ z, ENNReal.ofReal (Real.exp (-√((t : ℝ) * nsq z))) ∂g3 := by
  have hf : Measurable fun z : ℝ × ℝ × ℝ => ENNReal.ofReal (Real.exp (-√(nsq z))) :=
    measurable_nsq.sqrt.neg.exp.ennreal_ofReal
  have h1 := (((eval_one t).prod ((eval_one t).prod (eval_one t))).comp S04B1.measurePreserving_three).lintegral_comp hf
  have h2 := ((scale_one t).prod ((scale_one t).prod (scale_one t))).lintegral_comp hf
  refine Eq.trans ?_ (h1.trans (h2.symm.trans ?_))
  · refine lintegral_congr fun v => ?_
    simp [condPos, nsq, add_assoc]
  · refine lintegral_congr fun z => ?_
    simp only [nsq, Prod.map, mul_pow, Real.sq_sqrt t.coe_nonneg, mul_add]

theorem lintegral_of_integral_pos {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ} (h0 : 0 ≤ᵐ[μ] f) (h : 0 < ∫ x, f x ∂μ) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂μ = ENNReal.ofReal (∫ x, f x ∂μ) :=
  (ofReal_integral_eq_lintegral_ofReal (Integrable.of_integral_ne_zero h.ne') h0).symm

theorem time_sqrt {n : ℝ} (hn : 0 < n) : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-√(t * n))) = ENNReal.ofReal (2 / n) := by
  have h : ∫ t in Ioi (0 : ℝ), Real.exp (-√(t * n)) = 2 / n := by
    have h1 := integral_exp_neg_mul_rpow (p := 1 / 2) (b := √n) (by norm_num) (Real.sqrt_pos.2 hn)
    have h2 : √n ^ (-1 / (1 / 2) : ℝ) = n⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn.le, ← Real.rpow_neg_one]; norm_num
    have h3 : Real.Gamma (1 / (1 / 2) + 1) = 2 := by
      rw [show (1 / (1 / 2) + 1 : ℝ) = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num
    rw [h2, h3] at h1
    rw [div_eq_inv_mul, ← h1]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    simp only [← Real.sqrt_eq_rpow]
    rw [Real.sqrt_mul (le_of_lt ht)]; ring_nf
  rw [lintegral_of_integral_pos (ae_of_all _ fun _ => (Real.exp_pos _).le) (by rw [h]; positivity), h]

theorem time_exp {n : ℝ} (hn : 0 < n) : ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(s / 2 * n))) = ENNReal.ofReal (2 / n) := by
  have h : ∫ s in Ioi (0 : ℝ), Real.exp (-(s / 2 * n)) = 2 / n := by
    have h1 := integral_exp_mul_Ioi (a := -(n / 2)) (by linarith) 0
    rw [show (2 / n : ℝ) = -Real.exp (-(n / 2) * 0) / -(n / 2) by simp]
    rw [← h1]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    ring_nf
  rw [lintegral_of_integral_pos (ae_of_all _ fun _ => (Real.exp_pos _).le) (by rw [h]; positivity), h]

theorem gauss_one {s : ℝ} (hs : 0 < s) : ∫⁻ x, ENNReal.ofReal (Real.exp (-(s / 2 * x ^ 2))) ∂g1 = ENNReal.ofReal ((√(1 + s))⁻¹) := by
  have hm : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (-(s / 2 * x ^ 2))) := by fun_prop
  unfold g1
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero, lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hm]
  have h : ∫ x : ℝ, (√(2 * Real.pi))⁻¹ * Real.exp (-((1 + s) / 2) * x ^ 2) = (√(1 + s))⁻¹ := by
    rw [integral_const_mul, integral_gaussian, show Real.pi / ((1 + s) / 2) = 2 * Real.pi / (1 + s) by field_simp,
      Real.sqrt_div (by positivity)]
    have : √(2 * Real.pi) ≠ 0 := by positivity
    field_simp
  rw [← h, ← lintegral_of_integral_pos (ae_of_all _ fun _ => by positivity) (by rw [h]; positivity)]
  refine lintegral_congr fun x => ?_
  simp only [Pi.mul_apply, gaussianPDF, gaussianPDFReal]
  rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add]
  congr 3
  · simp
  · simp; ring

theorem gauss_three {s : ℝ} (hs : 0 < s) : ∫⁻ z, ENNReal.ofReal (Real.exp (-(s / 2 * nsq z))) ∂g3 = ENNReal.ofReal ((s + 1) ^ (-(3 / 2) : ℝ)) := by
  have hm : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (-(s / 2 * x ^ 2))) := by fun_prop
  have hm2 : Measurable fun q : ℝ × ℝ => ENNReal.ofReal (Real.exp (-(s / 2 * q.1 ^ 2))) * ENNReal.ofReal (Real.exp (-(s / 2 * q.2 ^ 2))) := by
    fun_prop
  calc _ = ∫⁻ z : ℝ × ℝ × ℝ, ENNReal.ofReal (Real.exp (-(s / 2 * z.1 ^ 2))) *
        (ENNReal.ofReal (Real.exp (-(s / 2 * z.2.1 ^ 2))) * ENNReal.ofReal (Real.exp (-(s / 2 * z.2.2 ^ 2)))) ∂g3 := by
        refine lintegral_congr fun z => ?_
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_add]
        congr 2; unfold nsq; ring
    _ = _ := by
        rw [lintegral_prod_mul hm.aemeasurable hm2.aemeasurable, lintegral_prod_mul hm.aemeasurable hm.aemeasurable, gauss_one hs,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hp : 0 < s + 1 := by linarith
        have e : (√(1 + s))⁻¹ = (s + 1) ^ (-(1 / 2) : ℝ) := by rw [Real.rpow_neg hp.le, Real.sqrt_eq_rpow, add_comm]
        rw [e, ← Real.rpow_add hp, ← Real.rpow_add hp]; norm_num

theorem power_two : ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal ((s + 1) ^ (-(3 / 2) : ℝ)) = 2 := by
  have h : ∫ s in Ioi (0 : ℝ), (s + 1) ^ (-(3 / 2) : ℝ) = 2 := by
    have h1 := integral_Ioi_rpow_of_lt (a := -(3 / 2)) (by norm_num) one_pos
    have h2 := (measurePreserving_add_right volume (1 : ℝ)).setIntegral_preimage_emb (measurableEmbedding_addRight 1)
      (fun x : ℝ => x ^ (-(3 / 2) : ℝ)) (Ioi 1)
    rw [show (fun x : ℝ => x + 1) ⁻¹' Ioi 1 = Ioi 0 by ext x; simp, h1] at h2
    rw [h2]; norm_num
  rw [lintegral_of_integral_pos ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun s hs => Real.rpow_nonneg (by linarith [mem_Ioi.1 hs]) _))
    (by rw [h]; norm_num), h]
  simp

theorem ae_nsq_pos : ∀ᵐ z ∂g3, 0 < nsq z := by
  have : NullSingletonClass g1 := nullSingletonClass_gaussianReal one_ne_zero
  have h : ∀ᵐ x ∂g1, x ≠ 0 := by
    rw [ae_iff]; simp
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h] with z hz
  have := sq_pos_of_ne_zero hz
  unfold nsq; positivity

/-- One half-line gives two. -/
theorem half_line : ∫⁻ t in Ioi (0 : ℝ), ∫⁻ v, ENNReal.ofReal (Real.exp (-condPos 1 0 v t.toNNReal)) ∂vectorWiener = 2 := by
  have hn : Measurable fun q : ℝ × ℝ × ℝ × ℝ => nsq q.2 := measurable_nsq.comp measurable_snd
  calc _ = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ z, ENNReal.ofReal (Real.exp (-√(t * nsq z))) ∂g3 := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        simp only [half_eq, Real.coe_toNNReal t (le_of_lt ht)]
    _ = ∫⁻ z, (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-√(t * nsq z)))) ∂g3 :=
        lintegral_lintegral_swap (measurable_fst.mul hn).sqrt.neg.exp.ennreal_ofReal.aemeasurable
    _ = ∫⁻ z, (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(s / 2 * nsq z)))) ∂g3 := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_nsq_pos] with z hz
        rw [time_sqrt hz, time_exp hz]
    _ = ∫⁻ s in Ioi (0 : ℝ), ∫⁻ z, ENNReal.ofReal (Real.exp (-(s / 2 * nsq z))) ∂g3 :=
        (lintegral_lintegral_swap ((measurable_fst.div_const 2).mul hn).neg.exp.ennreal_ofReal.aemeasurable).symm
    _ = _ := by
        rw [← power_two]
        exact setLIntegral_congr_fun measurableSet_Ioi fun s hs => gauss_three hs

theorem measurable_half (s : ℝ≥0) : Measurable fun v : VectorPath => Real.exp (-condPos 1 0 v s) :=
  (P44.measurable_condPos_general (fun _ => 0) id (fun _ => s) measurable_const measurable_id measurable_const).neg.exp

theorem ofReal_half (s : ℝ≥0) : ENNReal.ofReal (∫ v, Real.exp (-condPos 1 0 v s) ∂vectorWiener) =
    ∫⁻ v, ENNReal.ofReal (Real.exp (-condPos 1 0 v s)) ∂vectorWiener := by
  refine ofReal_integral_eq_lintegral_ofReal ?_ (ae_of_all _ fun _ => (Real.exp_pos _).le)
  refine Integrable.of_bound (measurable_half s).aestronglyMeasurable 1 (ae_of_all _ fun v => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
  exact Real.sqrt_nonneg _

theorem green_pos {t : ℝ} (ht : 0 ≤ t) : ENNReal.ofReal (S08.greenIntegrand t) =
    ∫⁻ v, ENNReal.ofReal (Real.exp (-condPos 1 0 v t.toNNReal)) ∂vectorWiener := by
  rw [← ofReal_half]
  have h := (measurePreserving_fst (μ := vectorWiener) (ν := vectorWiener.prod lateralLaw)).map_eq
  congr 1
  rw [← h, integral_map measurable_fst.aemeasurable (measurable_half _).aestronglyMeasurable]
  simp only [S08.greenIntegrand, radialDeficit, ht, ite_true, shapeLaw]

theorem green_neg {t : ℝ} (ht : t < 0) : ENNReal.ofReal (S08.greenIntegrand t) =
    ∫⁻ v, ENNReal.ofReal (Real.exp (-condPos 1 0 v (-t).toNNReal)) ∂vectorWiener := by
  rw [← ofReal_half]
  have h := ((measurePreserving_fst (μ := vectorWiener) (ν := lateralLaw)).comp
    (measurePreserving_snd (μ := vectorWiener) (ν := vectorWiener.prod lateralLaw))).map_eq
  congr 1
  rw [← h, integral_map (measurable_fst.comp measurable_snd).aemeasurable (measurable_half _).aestronglyMeasurable]
  simp only [S08.greenIntegrand, radialDeficit, not_le.2 ht, ite_false, shapeLaw, Function.comp]

/-- **Gap3 of P620**: `∫ E exp(-R_T) dT = 4`. -/
theorem Gap3_of : P620.Gap3 := by
  unfold P620.Gap3
  rw [← lintegral_add_compl _ (measurableSet_Ioi (a := (0 : ℝ))), compl_Ioi, setLIntegral_congr Iio_ae_eq_Iic.symm,
    setLIntegral_congr_fun measurableSet_Ioi fun t ht => green_pos (le_of_lt ht), half_line,
    setLIntegral_congr_fun measurableSet_Iio fun t ht => green_neg ht]
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding
    (fun t => ∫⁻ v, ENNReal.ofReal (Real.exp (-condPos 1 0 v t.toNNReal)) ∂vectorWiener) (Ioi 0)
  rw [show Neg.neg ⁻¹' Ioi (0 : ℝ) = Iio 0 by ext x; simp] at h
  rw [h, half_line]
  norm_num

end CriticalFK.P774
