import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! P285, 6: real analysis: the length as a function of a point of the half line with Lebesgue measure, the mass of the
lengths cut off at 1, and Scheffé's lemma. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace CriticalFK.P285

/-- The length with tail `M l^{-b} / b = v`. -/
def size (M b v : ℝ) : ℝ := (M / (b * v)) ^ (1 / b)

theorem size_pos {M b v : ℝ} (hM : 0 < M) (hb : 0 < b) (hv : 0 < v) : 0 < size M b v := by unfold size; positivity

theorem size_neg {M b v : ℝ} (hM : 0 < M) (hb : 0 < b) (hv : 0 < v) : size M b v ^ (-b) = b * v / M := by
  unfold size
  rw [← Real.rpow_mul (by positivity), show 1 / b * -b = -1 by field_simp, Real.rpow_neg_one, inv_div]

theorem measurable_size (M b : ℝ) : Measurable (size M b) := by unfold size; fun_prop

theorem size_tendsto {M b : ℕ → ℝ} {M₀ b₀ v : ℝ} (hM : Tendsto M atTop (𝓝 M₀)) (hb : Tendsto b atTop (𝓝 b₀))
    (hM₀ : 0 < M₀) (hb₀ : 0 < b₀) (hv : 0 < v) : Tendsto (fun n => size (M n) (b n) v) atTop (𝓝 (size M₀ b₀ v)) := by
  unfold size
  refine Tendsto.rpow (hM.div (hb.mul_const v) (by positivity)) (tendsto_const_nhds.div hb hb₀.ne') (Or.inl ?_)
  positivity

theorem lintegral_size {M b : ℝ} (hM : 0 < M) (hb : 0 < b) (F : ℝ → ℝ≥0∞) :
    ∫⁻ v in Ioi 0, F (size M b v) = ENNReal.ofReal M * ∫⁻ l in Ioi 0, ENNReal.ofReal (l ^ (-1 - b)) * F l := by
  have hinv : ∀ l, 0 < l → size M b (M / b * l ^ (-b)) = l := by
    intro l hl
    unfold size
    have : M / (b * (M / b * l ^ (-b))) = l ^ b := by
      rw [Real.rpow_neg hl.le]; field_simp
    rw [this, ← Real.rpow_mul hl.le, mul_one_div_cancel hb.ne', Real.rpow_one]
  have him : (fun l : ℝ => M / b * l ^ (-b)) '' Ioi 0 = Ioi 0 := by
    ext v
    constructor
    · rintro ⟨l, hl, rfl⟩
      have : (0 : ℝ) < l := hl
      show 0 < M / b * l ^ (-b); positivity
    · intro hv
      have hv : 0 < v := hv
      refine ⟨size M b v, size_pos hM hb hv, ?_⟩
      show M / b * size M b v ^ (-b) = v
      rw [size_neg hM hb hv]; field_simp
  have hd : ∀ l ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun l : ℝ => M / b * l ^ (-b)) (M / b * (-b * l ^ (-b - 1))) (Ioi 0) l :=
    fun l hl => ((Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hl))).const_mul _).hasDerivWithinAt
  have hi : InjOn (fun l : ℝ => M / b * l ^ (-b)) (Ioi 0) := fun x hx y hy h => by
    have := congrArg (size M b) h
    simpa only [hinv x hx, hinv y hy] using this
  have key := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hd hi (fun v => F (size M b v))
  rw [him] at key
  rw [key, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioi fun l (hl : 0 < l) => ?_
  have e : M / b * (-b * l ^ (-b - 1)) = -(M * l ^ (-1 - b)) := by
    rw [show -b - 1 = -1 - b by ring]; field_simp
  rw [hinv l hl, e, abs_neg, abs_of_nonneg (by positivity), ENNReal.ofReal_mul hM.le, mul_assoc]

/-- The mass of the lengths cut off at 1. -/
theorem cut_mass {b : ℝ} (h0 : 0 < b) (h1 : b < 1) :
    ∫⁻ l in Ioi (0 : ℝ), ENNReal.ofReal (l ^ (-1 - b)) * ENNReal.ofReal (min l 1) =
      ENNReal.ofReal (1 / (1 - b)) + ENNReal.ofReal (1 / b) := by
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one (α := ℝ)), lintegral_union measurableSet_Ioi
    (Set.disjoint_left.2 fun x hx hx' => absurd hx.2 (not_le.2 hx'))]
  congr 1
  · have e : ∫⁻ l in Ioc (0 : ℝ) 1, ENNReal.ofReal (l ^ (-1 - b)) * ENNReal.ofReal (min l 1) =
        ∫⁻ l in Ioc (0 : ℝ) 1, ENNReal.ofReal (l ^ (-b)) := by
      refine setLIntegral_congr_fun measurableSet_Ioc fun l hl => ?_
      have hl0 : 0 < l := hl.1
      rw [← ENNReal.ofReal_mul (by positivity), min_eq_left hl.2]
      congr 1
      nth_rw 2 [← Real.rpow_one l]
      rw [← Real.rpow_add hl0]; congr 1; ring
    have hi : IntegrableOn (fun l : ℝ => l ^ (-b)) (Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    rw [e, ← ofReal_integral_eq_lintegral_ofReal hi
      ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun l hl => Real.rpow_nonneg hl.1.le _)),
      ← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl (by linarith))]
    congr 1
    rw [Real.one_rpow, Real.zero_rpow (by linarith), sub_zero]; congr 1; ring
  · have e : ∫⁻ l in Ioi (1 : ℝ), ENNReal.ofReal (l ^ (-1 - b)) * ENNReal.ofReal (min l 1) =
        ∫⁻ l in Ioi (1 : ℝ), ENNReal.ofReal (l ^ (-1 - b)) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun l (hl : 1 < l) => ?_
      rw [min_eq_right hl.le, ENNReal.ofReal_one, mul_one]
    rw [e, ← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos)
      ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun l (hl : 1 < l) => Real.rpow_nonneg (by linarith) _)),
      integral_Ioi_rpow_of_lt (by linarith) one_pos]
    congr 1
    rw [Real.one_rpow, show -1 - b + 1 = -b by ring, neg_div_neg_eq]

/-- **Scheffé's lemma.** -/
theorem scheffe {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} {h : ℕ → Z → ℝ} {h₀ : Z → ℝ} (hm : ∀ n, Measurable (h n))
    (hm₀ : Measurable h₀) (hp : ∀ᵐ z ∂μ, Tendsto (fun n => h n z) atTop (𝓝 (h₀ z))) (nn : ∀ n, ∀ᵐ z ∂μ, 0 ≤ h n z)
    (nn₀ : ∀ᵐ z ∂μ, 0 ≤ h₀ z)
    (hi : Tendsto (fun n => ∫⁻ z, ENNReal.ofReal (h n z) ∂μ) atTop (𝓝 (∫⁻ z, ENNReal.ofReal (h₀ z) ∂μ)))
    (hf : ∫⁻ z, ENNReal.ofReal (h₀ z) ∂μ ≠ ⊤) :
    Tendsto (fun n => ∫⁻ z, ENNReal.ofReal |h n z - h₀ z| ∂μ) atTop (𝓝 0) := by
  have hK : Tendsto (fun n => ∫⁻ z, ENNReal.ofReal (h₀ z - h n z) ∂μ) atTop (𝓝 (∫⁻ _, 0 ∂μ)) := by
    refine tendsto_lintegral_of_dominated_convergence' (fun z => ENNReal.ofReal (h₀ z))
      (fun n => (hm₀.sub (hm n)).ennreal_ofReal.aemeasurable) (fun n => ?_) hf ?_
    · filter_upwards [nn n] with z hz
      exact ENNReal.ofReal_le_ofReal (by linarith)
    · filter_upwards [hp] with z hz
      have := ENNReal.tendsto_ofReal (hz.const_sub (h₀ z))
      simpa using this
  rw [lintegral_zero] at hK
  have key : ∀ n, ∫⁻ z, ENNReal.ofReal |h n z - h₀ z| ∂μ =
      (∫⁻ z, ENNReal.ofReal (h n z) ∂μ) + 2 * (∫⁻ z, ENNReal.ofReal (h₀ z - h n z) ∂μ) - ∫⁻ z, ENNReal.ofReal (h₀ z) ∂μ := by
    intro n
    refine ENNReal.eq_sub_of_add_eq hf ?_
    have hs : Measurable fun z => ENNReal.ofReal (h₀ z - h n z) := (hm₀.sub (hm n)).ennreal_ofReal
    rw [← lintegral_const_mul _ hs, ← lintegral_add_left (hm n).ennreal_ofReal,
      ← lintegral_add_right _ hm₀.ennreal_ofReal]
    refine lintegral_congr_ae ?_
    filter_upwards [nn n, nn₀] with z h1 h2
    rw [← ENNReal.ofReal_add (abs_nonneg _) h2]
    rcases le_total (h₀ z) (h n z) with h3 | h3
    · rw [ENNReal.ofReal_of_nonpos (show h₀ z - h n z ≤ 0 by linarith), mul_zero, add_zero, abs_of_nonneg (by linarith)]
      congr 1; ring
    · rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add h1 (by linarith), abs_of_nonpos (by linarith)]
      congr 1; ring
  simp only [key]
  have h1 := hi.add (ENNReal.Tendsto.const_mul (a := 2) hK (Or.inr (by simp)))
  rw [mul_zero, add_zero] at h1
  have h2 := ENNReal.Tendsto.sub h1 (tendsto_const_nhds (x := ∫⁻ z, ENNReal.ofReal (h₀ z) ∂μ)) (Or.inl hf)
  rwa [tsub_self] at h2

/-- Convergence of integrals to 0 gives almost sure convergence along a subsequence. -/
theorem exists_subseq {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} {e : ℕ → Z → ℝ≥0∞} (hm : ∀ n, AEMeasurable (e n) μ)
    (h : Tendsto (fun n => ∫⁻ z, e n z ∂μ) atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ z ∂μ, Tendsto (fun i => e (ns i) z) atTop (𝓝 0) := by
  have h1 : ∀ k : ℕ, ∀ᶠ n in atTop, ∫⁻ z, e n z ∂μ < ENNReal.ofReal ((1 / 2) ^ k) := fun k =>
    h.eventually (gt_mem_nhds (by simp))
  obtain ⟨ns, hns, h2⟩ := extraction_forall_of_eventually h1
  refine ⟨ns, hns, ?_⟩
  have h3 : ∫⁻ z, ∑' k, e (ns k) z ∂μ ≠ ⊤ := by
    rw [lintegral_tsum fun k => hm _]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun k => (h2 k).le)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) (summable_geometric_two)]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top' (AEMeasurable.tsum fun k => hm (ns k)) h3] with z hz
  exact ENNReal.tendsto_atTop_zero_of_tsum_ne_top hz.ne

end CriticalFK.P285
