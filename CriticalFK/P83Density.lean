import CriticalFK.S03DefsUnits
import CriticalFK.F05VolumeCriterion
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! The limiting volume density: continuity, integrability and Fourier inversion. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal FourierTransform
namespace CriticalFK.P83
open CriticalFK.S03

lemma d_nonneg (s y : ℝ) : 0 ≤ d s y := by unfold d; split_ifs <;> positivity

lemma d_le {s : ℝ} (hs : 0 < s) {y : ℝ} (hy : 0 < y) : d s y ≤ 6/s^4*y := by
  simp only [d, ite_eq_left hy]
  have h := Real.pow_div_factorial_le_exp (s^2/y) (by positivity) 3
  have e : Real.exp (-s^2/y) = (Real.exp (s^2/y))⁻¹ := by rw [← Real.exp_neg]; congr 1; ring
  rw [e]
  calc s^2/y^2*(Real.exp (s^2/y))⁻¹ ≤ s^2/y^2*((s^2/y)^3/(Nat.factorial 3))⁻¹ := by gcongr
    _ = 6/s^4*y := by norm_num [Nat.factorial]; field_simp

lemma continuous_d {s : ℝ} (hs : 0 < s) : Continuous (d s) := by
  rw [continuous_iff_continuousAt]
  intro y
  rcases lt_trichotomy y 0 with hy | hy | hy
  · have : d s =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hy] with x hx
      simp [d, not_lt.mpr (show x < 0 from hx).le]
    exact continuousAt_const.congr this.symm
  · subst hy
    have h0 : d s 0 = 0 := by simp [d]
    unfold ContinuousAt
    rw [h0]
    have hlim : Tendsto (fun y : ℝ => 6/s^4*|y|) (𝓝 0) (𝓝 0) := by
      have : Continuous (fun y : ℝ => 6/s^4*|y|) := by fun_prop
      simpa using this.tendsto 0
    refine squeeze_zero (d_nonneg s) (fun y => ?_) hlim
    rcases le_or_gt y 0 with hy | hy
    · simp only [d, ite_eq_right hy.not_gt]; positivity
    · rw [abs_of_pos hy]; exact d_le hs hy
  · have : d s =ᶠ[𝓝 y] fun x => s^2/x^2*Real.exp (-s^2/x) := by
      filter_upwards [Ioi_mem_nhds hy] with x hx
      simp only [d, ite_eq_left (show 0 < x from hx)]
    refine ContinuousAt.congr ?_ this.symm
    have h1 := hy.ne'
    fun_prop (disch := simp [h1])

lemma integrable_d {s : ℝ} (hs : 0 < s) [IsFiniteMeasure (inverseExponentialLaw s)] :
    Integrable (d s) := by
  refine ⟨(continuous_d hs).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (d_nonneg s))]
  have := measure_lt_top (inverseExponentialLaw s) univ
  rwa [inverseExponentialLaw, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at this

lemma charFun_density {s : ℝ} (hs : 0 < s) (t : ℝ) : charFun (inverseExponentialLaw s) t =
    ∫ y : ℝ, F05.phase (t*y) * (d s y : ℂ) := by
  rw [charFun_apply_real, inverseExponentialLaw,
    integral_withDensity_eq_integral_toReal_smul (by have := continuous_d hs; fun_prop)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [ENNReal.toReal_ofReal (d_nonneg s y), Complex.real_smul, F05.phase]
  push_cast; ring

/-- Inversion in the normalization of F05. -/
lemma inversion {s : ℝ} (hs : 0 < s) [IsFiniteMeasure (inverseExponentialLaw s)]
    (hi : Integrable (charFun (inverseExponentialLaw s))) (x : ℝ) :
    F05.inverseFourier (charFun (inverseExponentialLaw s)) x = (d s x : ℂ) := by
  set g : ℝ → ℂ := fun y => (d s y : ℂ)
  have hg : Integrable g := (integrable_d hs).ofReal
  have hgc : Continuous g := Complex.continuous_ofReal.comp (continuous_d hs)
  have hF : 𝓕 g = fun w => charFun (inverseExponentialLaw s) (-(2*Real.pi)*w) := by
    ext w
    rw [Real.fourier_real_eq_integral_exp_smul, charFun_density hs]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [g, F05.phase, smul_eq_mul]
    congr 2; push_cast; ring
  have hpi : -(2*Real.pi) ≠ 0 := by have := Real.pi_pos; linarith
  have hFi : Integrable (𝓕 g) := by rw [hF]; exact hi.comp_mul_left' hpi
  have h := congr_fun (hgc.fourierInv_fourier_eq hg hFi) x
  rw [Real.fourierInv_eq', hF] at h
  change _ = g x
  rw [← h]
  have hc := Measure.integral_comp_mul_left
    (fun u => F05.phase (-u*x) * charFun (inverseExponentialLaw s) u) (-(2*Real.pi))
  have hl : ∫ w : ℝ, Complex.exp (↑(2*Real.pi*inner ℝ w x)*Complex.I) •
      (fun w => charFun (inverseExponentialLaw s) (-(2*Real.pi)*w)) w =
      ∫ w : ℝ, F05.phase (-(-(2*Real.pi)*w)*x) *
        charFun (inverseExponentialLaw s) (-(2*Real.pi)*w) := by
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only [F05.phase, smul_eq_mul, RCLike.inner_apply, conj_trivial]
    congr 2; push_cast; ring
  rw [hl, hc]
  unfold F05.inverseFourier
  rw [inv_neg, abs_neg, abs_of_pos (by positivity), Complex.real_smul]
  push_cast; rfl

lemma density_eq (x : ℝ) : F05.volumeDensity x = h x := by
  have : (Real.pi/√8)^2 = Real.pi^2/8 := by rw [div_pow, Real.sq_sqrt (by norm_num)]
  simp only [F05.volumeDensity, h, d, this, neg_div]

end CriticalFK.P83
