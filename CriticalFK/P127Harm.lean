import MoT.S03A10AB
import MoT.S03A1AG
import QLE.GaMain
import QLE.GiGauss
import QLE.GbMain
import QLE.BcMain
import QLE.BjBasic

/-! P127: the harmonic Gaussian series on a ball at its distance from the circle is rarely below `δ log r`.
Mean value property, tangent line of the exponential, exponential moment of one value, Tonelli. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint QLE.Skel
open scoped ENNReal NNReal Real
namespace CriticalFK.P127
open MoT.S03A1A (atScale_nonneg integral_atScale_one integrable_atScale atScale_off IsMoll mean_harm)
open MoT.S03A10A (isMoll_rb rb)
open MoT (atScale)

theorem harmonic_Yf {x : Seq} (hx : QLE.Ga.Grow x) : InnerProductSpace.HarmonicOnNhd (Yf x) (Metric.ball 0 1) := by
  have h := (QLE.Ga.stateOf x).2.1
  intro z hz
  refine (InnerProductSpace.harmonicAt_congr_nhds ?_).1 (h z hz)
  filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw using QLE.Ga.stateOf_eq_Yf hx hw

/-- Tangent line of the exponential against a probability density. -/
theorem exp_mean_le {u ρ : ℂ → ℝ} {m : ℝ} (h0 : ∀ z, 0 ≤ ρ z) (h1 : ∫ z, ρ z = 1) (iρ : Integrable ρ)
    (iu : Integrable fun z => u z * ρ z) (ie : Integrable fun z => Real.exp (u z) * ρ z) (hm : ∫ z, u z * ρ z = m) :
    Real.exp m ≤ ∫ z, Real.exp (u z) * ρ z := by
  have e : ∫ z, Real.exp m * ((1 - m) * ρ z + u z * ρ z) = Real.exp m := by
    rw [integral_const_mul, integral_add (iρ.const_mul _) iu, integral_const_mul, h1, hm]; ring
  rw [← e]
  refine integral_mono (((iρ.const_mul _).add iu).const_mul _) ie fun z => ?_
  have h2 : Real.exp m * (1 + (u z - m)) ≤ Real.exp (u z) := by
    calc _ ≤ Real.exp m * Real.exp (u z - m) := mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (u z - m)]) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have := mul_le_mul_of_nonneg_right h2 (h0 z)
  simp only
  linarith

/-- One value of an exponential of a harmonic function is below its area mean. -/
theorem exp_harm_le {M : ℝ} (hM : ∀ z, |rb z| ≤ M) {f : ℂ → ℝ} (hf : InnerProductSpace.HarmonicOnNhd f (Metric.ball 0 1))
    (a : ℝ) {w y : ℂ} {r : ℝ} (hr : 0 < r) (hU : Metric.closedBall w (3 * r) ⊆ Metric.ball 0 1)
    (hy : y ∈ Metric.closedBall w (2 * r)) :
    ENNReal.ofReal (Real.exp (a * f y)) ≤ ENNReal.ofReal (M / r ^ 2) *
      ∫⁻ z in Metric.closedBall w (3 * r), ENNReal.ofReal (Real.exp (a * f z)) := by
  set s := -Real.log r with hs
  have es : Real.exp (-s) = r := by rw [hs, neg_neg, Real.exp_log hr]
  have es' : Real.exp s = r⁻¹ := by rw [hs, Real.exp_neg, Real.exp_log hr]
  have H := isMoll_rb
  have hB : Metric.closedBall y r ⊆ Metric.closedBall w (3 * r) :=
    Metric.closedBall_subset_closedBall' (by linarith [Metric.mem_closedBall.1 hy])
  have hf' : InnerProductSpace.HarmonicOnNhd (fun z => a * f z) (Metric.ball 0 1) := fun z hz => (hf z hz).const_smul (c := a)
  have hmv := mean_harm H Metric.isOpen_ball hf' (t := y) (s := s) (by rw [es]; exact hB.trans hU)
  have hcf : ContinuousOn f (Metric.ball 0 1) := fun z hz => (hf z hz).1.continuousAt.continuousWithinAt
  set ρ := atScale rb y s with hρ
  have cρ : Continuous ρ := (MoT.S03A1A.atScale_smooth H y s).continuous
  have sρ : HasCompactSupport ρ := MoT.S03A1A.atScale_compact H y s
  have tρ : tsupport ρ ⊆ Metric.ball 0 1 := (MoT.S03A1A.atScale_tsupport H y s).trans (by rw [es]; exact hB.trans hU)
  have key : ∀ g : ℂ → ℝ, ContinuousOn g (Metric.ball 0 1) → Integrable fun z => g z * ρ z := fun g hg => by
    have h1 : IntegrableOn (fun z => g z * ρ z) (tsupport ρ) :=
      ((hg.mono tρ).mul cρ.continuousOn).integrableOn_compact sρ
    refine h1.integrable_of_forall_notMem_eq_zero fun z hz => ?_
    rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]
  have ie := key (fun z => Real.exp (a * f z)) ((continuousOn_const.mul hcf).rexp)
  have h1 := exp_mean_le (u := fun z => a * f z) (ρ := ρ) (atScale_nonneg H y s) (integral_atScale_one H y s) (integrable_atScale H y s)
    (key _ (continuousOn_const.mul hcf)) ie hmv
  refine (ENNReal.ofReal_le_ofReal h1).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal ie (Eventually.of_forall fun z => mul_nonneg (Real.exp_pos _).le (atScale_nonneg H y s z)),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator Metric.isClosed_closedBall.measurableSet]
  refine lintegral_mono fun z => ?_
  by_cases hz : z ∈ Metric.closedBall w (3 * r)
  · rw [indicator_of_mem hz, ← ENNReal.ofReal_mul' (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    show Real.exp s ^ 2 * rb _ ≤ _
    rw [es', inv_pow, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hM _)) (by positivity)
  · have : ρ z = 0 := atScale_off H (by
      rw [es]; by_contra h
      exact hz (hB (Metric.mem_closedBall.2 (by rw [dist_eq_norm]; exact (not_le.1 h).le))))
    rw [this, mul_zero, ENNReal.ofReal_zero]; exact zero_le

/-- The exponential moment of one value. -/
theorem exp_moment {z : ℂ} {r a : ℝ} (hr : 0 < r) (hr1 : r < 1) (hz : ‖z‖ ≤ 1 - r) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (a * Yf x z)) ∂gam ≤ ENNReal.ofReal (r ^ (-a ^ 2)) := by
  have h0 := norm_nonneg z
  have hz1 : ‖z‖ < 1 := by linarith
  have H := QLE.Bc.law_Yf hz1
  have hp : r ≤ 1 - ‖z‖ ^ 2 := by nlinarith
  have hv : 0 ≤ -2 * Real.log (1 - ‖z‖ ^ 2) := by
    have := Real.log_nonpos (by linarith) (by nlinarith : 1 - ‖z‖ ^ 2 ≤ 1); linarith
  have i1 : Integrable (fun x => Real.exp (a * Yf x z)) gam :=
    H.integrable_comp (f := fun y => Real.exp (a * y)) (integrable_exp_mul_gaussianReal a)
  have h2 : ∫ x, Real.exp (a * Yf x z) ∂gam = _ := mgf_gaussianReal H a
  rw [← ofReal_integral_eq_lintegral_ofReal i1 (Eventually.of_forall fun x => (Real.exp_pos _).le), h2]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.rpow_def_of_pos hr, Real.coe_toNNReal _ hv]
  refine Real.exp_le_exp.2 ?_
  have h3 := Real.log_le_log hr hp
  nlinarith [mul_le_mul_of_nonneg_right h3 (sq_nonneg a)]

theorem harm_tail : ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → ∀ (w : ℂ) (r : ℝ), 0 < r → r < 1 →
    (∀ z ∈ Metric.closedBall w (3 * r), ‖z‖ ≤ 1 - r) →
    gam {x | ∃ y ∈ Metric.closedBall w (2 * r), (√2)⁻¹ * Yf x y < δ * Real.log r} ≤ ENNReal.ofReal (C * r ^ (δ ^ 2 / 2)) := by
  obtain ⟨M, hM0, hM⟩ := isMoll_rb.bdd
  refine ⟨9 * π * (M + 1), by positivity, fun δ hδ w r hr hr1 hw => ?_⟩
  have hU : Metric.closedBall w (3 * r) ⊆ Metric.ball 0 1 := fun z hz => mem_ball_zero_iff.2 (by linarith [hw z hz])
  set a : ℝ := -(δ * (√2)⁻¹) with ha
  have ha2 : a ^ 2 = δ ^ 2 / 2 := by
    rw [ha, neg_sq, mul_pow, inv_pow, Real.sq_sqrt zero_le_two]; ring
  let J : Seq → ℝ≥0∞ := fun x => ∫⁻ z in Metric.closedBall w (3 * r), ENNReal.ofReal (Real.exp (a * Yf x z))
  have mj : Measurable fun p : Seq × ℂ => ENNReal.ofReal (Real.exp (a * Yf p.1 p.2)) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul QLE.Bj.measurable_Yf))
  have mJ : Measurable J := mj.lintegral_prod_right'
  have EJ : ∫⁻ x, J x ∂gam ≤ ENNReal.ofReal (r ^ (-a ^ 2) * (π * (3 * r) ^ 2)) := by
    have : ∫⁻ x, J x ∂gam = ∫⁻ z in Metric.closedBall w (3 * r), ∫⁻ x, ENNReal.ofReal (Real.exp (a * Yf x z)) ∂gam :=
      lintegral_lintegral_swap mj.aemeasurable
    rw [this]
    refine (setLIntegral_mono measurable_const fun z hz => exp_moment (a := a) hr hr1 (hw z hz)).trans ?_
    have v : volume (Metric.closedBall w (3 * r)) = ENNReal.ofReal (π * (3 * r) ^ 2) := by
      rw [Complex.volume_closedBall, mul_comm, ENNReal.ofReal_mul Real.pi_pos.le, ENNReal.ofReal_pow (by positivity)]
      congr 1
      exact (ENNReal.ofReal_eq_coe_nnreal Real.pi_pos.le).symm
    rw [setLIntegral_const, v, ← ENNReal.ofReal_mul (by positivity)]
  -- the event
  have hsub : ∀ᵐ x ∂gam, x ∈ {x | ∃ y ∈ Metric.closedBall w (2 * r), (√2)⁻¹ * Yf x y < δ * Real.log r} →
      x ∈ {x | ENNReal.ofReal (r ^ (-δ ^ 2) * (r ^ 2 / (M + 1))) ≤ J x} := by
    filter_upwards [QLE.Gi.ae_grow] with x hx ⟨y, hy, hlt⟩
    have h1 := exp_harm_le (M := M + 1) (fun z => (hM z).trans (by linarith)) (harmonic_Yf hx) a hr hU hy
    have h2 : r ^ (-δ ^ 2) ≤ Real.exp (a * Yf x y) := by
      rw [Real.rpow_def_of_pos hr]
      refine Real.exp_le_exp.2 ?_
      rw [ha]; nlinarith
    have h3 := (ENNReal.ofReal_le_ofReal h2).trans h1
    show _ ≤ J x
    rw [ENNReal.ofReal_mul (by positivity)]
    refine (mul_le_mul_left h3 _).trans (le_of_eq ?_)
    rw [mul_right_comm, ← ENNReal.ofReal_mul (by positivity)]
    rw [show (M + 1) / r ^ 2 * (r ^ 2 / (M + 1)) = 1 by field_simp, ENNReal.ofReal_one, one_mul]
  have hpos : 0 < r ^ (-δ ^ 2) * (r ^ 2 / (M + 1)) := by positivity
  refine (measure_mono_ae hsub).trans ((meas_ge_le_lintegral_div mJ.aemeasurable (ENNReal.ofReal_pos.2 hpos).ne'
    ENNReal.ofReal_ne_top).trans ((ENNReal.div_le_div_right EJ _).trans ?_))
  rw [← ENNReal.ofReal_div_of_pos hpos]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [ha2]
  have e : r ^ (-(δ ^ 2 / 2)) = r ^ (-δ ^ 2) * r ^ (δ ^ 2 / 2) := by rw [← Real.rpow_add hr]; congr 1; ring
  have h4 : r ^ (-δ ^ 2) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
  rw [e]
  field_simp
  ring

end CriticalFK.P127
