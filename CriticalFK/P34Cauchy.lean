import CriticalFK.F04CauchyCharacteristic
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-! One-dimensional integrals of the symmetric Cauchy law: scaling, symmetry, the
function `g(s) = E(1 - exp(-s C^+))` and the Lévy–Khinchin type integrand of (11.17). -/

noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
namespace CriticalFK.P34

/-- Scaling: `cauchy(γ)` is the image of `cauchy(1)` under `x ↦ γ x`. -/
theorem cauchy_scale (γ : ℝ≥0) :
    cauchyMeasure 0 γ = (cauchyMeasure 0 1).map (fun x => (γ : ℝ) * x) := by
  have : IsProbabilityMeasure ((cauchyMeasure 0 1).map (fun x => (γ : ℝ) * x)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_map_mul, F04.cauchy_characteristic, F04.cauchy_characteristic]
  congr 3
  rw [abs_mul, abs_of_nonneg (NNReal.coe_nonneg γ)]; simp

theorem cauchy_neg (γ : ℝ≥0) : (cauchyMeasure 0 γ).map (fun x => -x) = cauchyMeasure 0 γ := by
  have : IsProbabilityMeasure ((cauchyMeasure 0 γ).map (fun x => -x)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  refine Measure.ext_of_charFun (funext fun t => ?_)
  have h : (fun x : ℝ => -x) = fun x => (-1 : ℝ) * x := by funext x; ring
  rw [h, charFun_map_mul, F04.cauchy_characteristic, F04.cauchy_characteristic]
  congr 3
  simp

lemma cauchy_singleton (x : ℝ) : cauchyMeasure 0 1 {x} = 0 := by
  rw [cauchyMeasure_of_scale_ne_zero 0 one_ne_zero]
  exact withDensity_absolutelyContinuous _ _ (Real.volume_singleton)

lemma cauchy_Ioi : (cauchyMeasure 0 1).real (Ioi 0) = 1 / 2 := by
  have h1 : (cauchyMeasure 0 1).real (Iio 0) = (cauchyMeasure 0 1).real (Ioi 0) := by
    conv_rhs => rw [← cauchy_neg 1]
    rw [measureReal_def, measureReal_def, Measure.map_apply (by fun_prop) measurableSet_Ioi]
    congr 2; ext x; simp
  have h2 : (cauchyMeasure 0 1).real (Iio 0) + (cauchyMeasure 0 1).real (Ioi 0) = 1 := by
    rw [← measureReal_union (by
        rw [Set.disjoint_left]; intro x h h'; exact lt_asymm (show x < 0 from h) h') measurableSet_Ioi,
      Iio_union_Ioi, measureReal_compl (measurableSet_singleton _)]
    simp [measureReal_def, cauchy_singleton]
  linarith

/-- The half-order moment is finite. -/
lemma integrable_sqrt : Integrable (fun x : ℝ => √(max 0 x)) (cauchyMeasure 0 1) := by
  rw [cauchyMeasure_of_scale_ne_zero 0 one_ne_zero]
  rw [integrable_withDensity_iff_integrable_smul' (measurable_cauchyPDF 0 1)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have h := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := 3 / 2)
    (by simp; norm_num)
  refine h.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  have h0 : 0 ≤ cauchyPDFReal 0 1 x := by
    unfold cauchyPDFReal; simp only [NNReal.coe_one]; positivity
  rw [cauchyPDF, ENNReal.toReal_ofReal h0, smul_eq_mul, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg h0 (Real.sqrt_nonneg _))]
  have hy : (0 : ℝ) < 1 + ‖x‖ ^ 2 := by positivity
  have h1 : √(max 0 x) ≤ (1 + ‖x‖ ^ 2) ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    have : max 0 x ≤ (1 + ‖x‖ ^ 2) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      refine Real.le_sqrt_of_sq_le ?_
      have : (max 0 x) ^ 2 ≤ x ^ 2 := by
        rcases le_total 0 x with h | h
        · rw [max_eq_right h]
        · rw [max_eq_left h]; nlinarith [sq_nonneg x]
      rw [Real.norm_eq_abs, sq_abs]; linarith
    calc _ ≤ ((1 + ‖x‖ ^ 2) ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) := by gcongr
      _ = _ := by rw [← Real.rpow_mul hy.le]; norm_num
  have h2 : cauchyPDFReal 0 1 x ≤ (1 + ‖x‖ ^ 2)⁻¹ := by
    unfold cauchyPDFReal
    rw [Real.norm_eq_abs, sq_abs]
    have hp : Real.pi⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
    have hi : 0 ≤ (1 + x ^ 2)⁻¹ := by positivity
    have : Real.pi⁻¹ * (1 + x ^ 2)⁻¹ ≤ 1 * (1 + x ^ 2)⁻¹ := mul_le_mul_of_nonneg_right hp hi
    calc _ = Real.pi⁻¹ * (1 + x ^ 2)⁻¹ := by simp [add_comm]
      _ ≤ _ := by linarith
  calc _ ≤ (1 + ‖x‖ ^ 2)⁻¹ * (1 + ‖x‖ ^ 2) ^ (1 / 4 : ℝ) := by gcongr
    _ = _ := by rw [← Real.rpow_neg_one, ← Real.rpow_add hy]; norm_num

/-- `g(s) = E (1 - exp(-s C^+))` for the standard Cauchy variable `C`. -/
def gfun (s : ℝ) : ℝ := ∫ x, (1 - Real.exp (-s * max 0 x)) ∂cauchyMeasure 0 1

lemma kernel_mem {s y : ℝ} (hs : 0 ≤ s) (hy : 0 ≤ y) :
    0 ≤ 1 - Real.exp (-s * y) ∧ 1 - Real.exp (-s * y) ≤ 1 := by
  have h1 : Real.exp (-s * y) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  exact ⟨by linarith, by linarith [Real.exp_pos (-s * y)]⟩

lemma integrable_kernel {s : ℝ} (hs : 0 ≤ s) {m : Measure ℝ} [IsFiniteMeasure m] :
    Integrable (fun x : ℝ => 1 - Real.exp (-s * max 0 x)) m := by
  refine Integrable.of_bound (C := 1) (by fun_prop) (ae_of_all _ fun x => ?_)
  have := kernel_mem hs (le_max_left 0 x)
  rw [Real.norm_eq_abs, abs_of_nonneg this.1]; exact this.2

lemma gfun_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ gfun s :=
  integral_nonneg fun x => (kernel_mem hs (le_max_left 0 x)).1

lemma gfun_mono {s t : ℝ} (hs : 0 ≤ s) (h : s ≤ t) : gfun s ≤ gfun t := by
  refine integral_mono (integrable_kernel hs) (integrable_kernel (hs.trans h)) fun x => ?_
  have : -t * max 0 x ≤ -s * max 0 x := by nlinarith [le_max_left 0 x]
  have := Real.exp_le_exp.2 this
  dsimp only; linarith

/-- `g(s)/s` is decreasing. -/
lemma gfun_div_anti {s t : ℝ} (hs : 0 < s) (h : s ≤ t) : gfun t / t ≤ gfun s / s := by
  have ht := hs.trans_le h
  rw [div_le_div_iff₀ ht hs, gfun, gfun, ← integral_mul_const, ← integral_mul_const]
  refine integral_mono ((integrable_kernel ht.le).mul_const _)
    ((integrable_kernel hs.le).mul_const _) fun x => ?_
  dsimp only
  set y := max 0 x
  -- convexity of `exp` on the segment from `0` to `-t y`
  have hc := convexOn_exp.2 (mem_univ (-t * y)) (mem_univ 0)
    (show 0 ≤ s / t by positivity) (show 0 ≤ 1 - s / t by
      rw [sub_nonneg, div_le_one ht]; exact h) (by ring)
  have e : (s / t) • (-t * y) + (1 - s / t) • (0 : ℝ) = -s * y := by
    simp only [smul_eq_mul]; field_simp; ring
  rw [e, Real.exp_zero] at hc
  simp only [smul_eq_mul, mul_one] at hc
  have h3 : t * Real.exp (-s * y) ≤ s * Real.exp (-t * y) + (t - s) := by
    calc _ ≤ t * (s / t * Real.exp (-t * y) + (1 - s / t)) := by gcongr
      _ = _ := by field_simp
  nlinarith

lemma one_sub_exp_le_sqrt {y : ℝ} (hy : 0 ≤ y) : 1 - Real.exp (-y) ≤ √y := by
  rcases le_total y 1 with h | h
  · have h1 := Real.add_one_le_exp (-y)
    have h2 : y ≤ √y := Real.le_sqrt_of_sq_le (by nlinarith)
    linarith
  · have : 1 ≤ √y := Real.one_le_sqrt.2 h
    linarith [Real.exp_pos (-y)]

lemma gfun_le_sqrt : ∃ K : ℝ, 0 ≤ K ∧ ∀ s, 0 ≤ s → gfun s ≤ K * √s := by
  refine ⟨∫ x, √(max 0 x) ∂cauchyMeasure 0 1, integral_nonneg fun _ => Real.sqrt_nonneg _,
    fun s hs => ?_⟩
  rw [gfun, ← integral_mul_const]
  refine integral_mono (integrable_kernel hs) (integrable_sqrt.mul_const _) fun x => ?_
  have h := one_sub_exp_le_sqrt (y := s * max 0 x) (mul_nonneg hs (le_max_left 0 x))
  rw [Real.sqrt_mul hs, mul_comm (√s)] at h
  dsimp only
  rwa [neg_mul]

lemma gfun_tendsto : Tendsto gfun atTop (𝓝 (1 / 2)) := by
  have h : ∫ x, (Ioi (0 : ℝ)).indicator (fun _ => (1 : ℝ)) x ∂cauchyMeasure 0 1 = 1 / 2 := by
    rw [integral_indicator_const _ measurableSet_Ioi, cauchy_Ioi]; simp
  rw [← h]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (Eventually.of_forall fun s => by fun_prop) ?_ (integrable_const _) (ae_of_all _ fun x => ?_)
  · filter_upwards [eventually_ge_atTop 0] with s hs
    refine ae_of_all _ fun x => ?_
    have := kernel_mem hs (le_max_left 0 x)
    rw [Real.norm_eq_abs, abs_of_nonneg this.1]; exact this.2
  · by_cases hx : 0 < x
    · rw [indicator_of_mem (show x ∈ Ioi 0 from hx), max_eq_right hx.le]
      have h1 : Tendsto (fun s : ℝ => -s * x) atTop atBot := by
        simpa [neg_mul] using (tendsto_id.atTop_mul_const hx)
      simpa using (Real.tendsto_exp_atBot.comp h1).const_sub 1
    · rw [indicator_of_notMem (show x ∉ Ioi 0 from hx), max_eq_left (not_lt.1 hx)]
      simp

/-- The transform of the positive part of a Cauchy variable of scale `γ`. -/
lemma cauchy_kernel_integral (a : ℝ) (γ : ℝ≥0) :
    ∫ x, (1 - Real.exp (-a * max 0 x)) ∂cauchyMeasure 0 γ = gfun (a * γ) := by
  rw [cauchy_scale, integral_map (by fun_prop) (by fun_prop), gfun]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  have : max 0 ((γ : ℝ) * x) = γ * max 0 x := by
    rw [mul_max_of_nonneg _ _ (NNReal.coe_nonneg γ), mul_zero]
  rw [this]; congr 2; ring

/-- The nonnegative integrand of (11.17), for the product `b = a c`. -/
def psi (b t : ℝ) : ℝ := Real.exp (-t) / t * gfun (b * t)

variable {b : ℝ}

lemma psi_nonneg (hb : 0 ≤ b) {t : ℝ} (ht : 0 < t) : 0 ≤ psi b t :=
  mul_nonneg (by positivity) (gfun_nonneg (by positivity))

lemma psi_anti (hb : 0 < b) : AntitoneOn (psi b) (Ioi 0) := by
  intro s hs t ht h
  have hs' : 0 < s := hs
  have ht' : 0 < t := ht
  have e (r : ℝ) (hr : 0 < r) : psi b r = b * (Real.exp (-r) * (gfun (b * r) / (b * r))) := by
    unfold psi; field_simp
  rw [e s hs, e t ht]
  refine mul_le_mul_of_nonneg_left ?_ hb.le
  exact mul_le_mul (Real.exp_le_exp.2 (by linarith))
    (gfun_div_anti (by positivity) (by gcongr))
    (div_nonneg (gfun_nonneg (by positivity)) (by positivity)) (Real.exp_pos _).le

lemma measurable_gfun : MonotoneOn gfun (Ici 0) := fun _ hs _ _ h => gfun_mono hs h

lemma psi_integrable (hb : 0 < b) : IntegrableOn (psi b) (Ioi 0) := by
  obtain ⟨K, hK, h⟩ := gfun_le_sqrt
  have hG := (Real.GammaIntegral_convergent (s := 1 / 2) (by norm_num)).const_mul (K * √b)
  refine Integrable.mono' hG ?_ ?_
  · exact (aemeasurable_restrict_of_antitoneOn measurableSet_Ioi (psi_anti hb)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    rw [Real.norm_eq_abs, abs_of_nonneg (psi_nonneg hb.le ht'), psi]
    have h1 := h (b * t) (by positivity)
    rw [Real.sqrt_mul hb.le] at h1
    have h2 : √t / t = t ^ ((1 / 2 : ℝ) - 1) := by
      rw [Real.rpow_sub_one ht'.ne', Real.sqrt_eq_rpow]
    calc _ ≤ Real.exp (-t) / t * (K * (√b * √t)) := by gcongr
      _ = K * √b * (Real.exp (-t) * (√t / t)) := by ring
      _ = _ := by rw [h2]

/-- The logarithmic lower bound: `∫ ψ_b ≥ λ log b - C` for `λ < 1/2`. -/
theorem psi_lower {l : ℝ} (hl : 0 < l) (hl2 : l < 1 / 2) :
    ∃ C : ℝ, ∀ b, 0 < b → l * Real.log b - C ≤ ∫ t in Ioi 0, psi b t := by
  obtain ⟨A, hA⟩ := (gfun_tendsto.eventually_const_lt hl2).exists_forall_of_atTop
  set B := max A 1
  have hB : 0 < B := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨l * (Real.log B + 1), fun b hb => ?_⟩
  have h0 : 0 ≤ ∫ t in Ioi 0, psi b t :=
    setIntegral_nonneg measurableSet_Ioi fun t ht => psi_nonneg hb.le ht
  rcases le_or_gt b B with hbB | hbB
  · have := Real.log_le_log hb hbB
    nlinarith
  have hd : 0 < B / b := by positivity
  have hd1 : B / b < 1 := (div_lt_one hb).2 hbB
  have hinv : IntervalIntegrable (fun t : ℝ => t⁻¹) volume (B / b) 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hd1.le]
    exact continuousOn_id.inv₀ fun t ht => (hd.trans_le ht.1).ne'
  have h1 : ∫ t in B / b..1, l * (t⁻¹ - 1) = l * (-Real.log (B / b) - (1 - B / b)) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub,
      integral_inv_of_pos hd one_pos, one_div, Real.log_inv]
    · simp
    · exact hinv
    · exact intervalIntegrable_const
  have hsub : Ioc (B / b) 1 ⊆ Ioi 0 := fun t ht => hd.trans ht.1
  have hii : IntervalIntegrable (fun t : ℝ => l * (t⁻¹ - 1)) volume (B / b) 1 :=
    (hinv.sub intervalIntegrable_const).const_mul _
  have h2 : ∫ t in B / b..1, l * (t⁻¹ - 1) ≤ ∫ t in Ioi 0, psi b t := by
    rw [intervalIntegral.integral_of_le hd1.le]
    refine (setIntegral_mono_on ((intervalIntegrable_iff_integrableOn_Ioc_of_le hd1.le).1 hii)
      ((psi_integrable hb).mono_set hsub) measurableSet_Ioc fun t ht => ?_).trans
      (setIntegral_mono_set (psi_integrable hb) ?_ (HasSubset.Subset.eventuallyLE hsub))
    · have ht0 : 0 < t := hsub ht
      have h3 : l ≤ gfun (b * t) := by
        refine (hA _ ((le_max_left A 1).trans ?_)).le
        have := (div_lt_iff₀ hb).1 ht.1
        change B ≤ b * t
        linarith
      have h4 : t⁻¹ - 1 ≤ Real.exp (-t) / t := by
        have := Real.add_one_le_exp (-t)
        rw [le_div_iff₀ ht0, sub_mul, inv_mul_cancel₀ ht0.ne']; linarith
      have h5 : 0 ≤ t⁻¹ - 1 := by
        rw [sub_nonneg]; exact (one_le_inv₀ ht0).2 ht.2
      calc _ ≤ gfun (b * t) * (t⁻¹ - 1) := mul_le_mul_of_nonneg_right h3 h5
        _ ≤ gfun (b * t) * (Real.exp (-t) / t) := mul_le_mul_of_nonneg_left h4 (hl.le.trans h3)
        _ = _ := by unfold psi; ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using psi_nonneg hb.le ht
  rw [h1, Real.log_div hB.ne' hb.ne'] at h2
  nlinarith

end CriticalFK.P34
