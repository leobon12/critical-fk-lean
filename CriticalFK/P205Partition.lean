import CriticalFK.P205Polar
import CriticalFK.P205Max

/-! P205: a smooth partition of the circle into two rotated arcs, and the Poisson integral as
a sum of two angular tests. -/
noncomputable section
open MeasureTheory Set Filter Topology Metric IGBlueprint CriticalFK.S10
open scoped ContDiff
namespace CriticalFK.P205

theorem cis_re (t : ℝ) : (cis t).re = Real.cos t := by
  unfold cis; exact Complex.exp_ofReal_mul_I_re t

theorem cis_smooth : ContDiff ℝ ∞ cis := by
  unfold cis
  exact (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp

/-- The weight of a point of the circle. -/
def share (ζ : ℂ) : ℝ := Real.smoothTransition (ζ.re + 1 / 2)

theorem share_smooth : ContDiff ℝ ∞ share :=
  Real.smoothTransition.contDiff.comp (Complex.reCLM.contDiff.add contDiff_const)

theorem share_add (ζ : ℂ) : share ζ + share (-ζ) = 1 := by
  unfold share Real.smoothTransition
  have h1 : 1 - (ζ.re + 1 / 2) = (-ζ).re + 1 / 2 := by simp; ring
  have h2 : 1 - ((-ζ).re + 1 / 2) = ζ.re + 1 / 2 := by simp; ring
  rw [h1, h2]
  have h3 := Real.smoothTransition.pos_denom (ζ.re + 1 / 2)
  rw [h1] at h3
  rw [add_comm (expNegInvGlue ((-ζ).re + 1 / 2)), ← add_div, div_self h3.ne']

/-- One half of the partition, as a function of the angle. -/
def sharp (t : ℝ) : ℝ := if t ∈ Ioo (-Real.pi) Real.pi then share (cis t) else 0

theorem sharp_zero {t : ℝ} (h : t ∉ Icc (-(2 * Real.pi / 3)) (2 * Real.pi / 3)) : sharp t = 0 := by
  unfold sharp
  split_ifs with h1
  · unfold share
    refine Real.smoothTransition.zero_of_nonpos ?_
    rw [cis_re, ← Real.cos_abs]
    have h2 : 2 * Real.pi / 3 ≤ |t| := by
      by_contra h3
      exact h (abs_le.1 (not_le.1 h3).le)
    have h3 := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity : (0:ℝ) ≤ 2 * Real.pi / 3)
      (abs_le.2 ⟨h1.1.le, h1.2.le⟩) h2
    have h4 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    linarith
  · rfl

theorem arc_sub : Icc (-(2 * Real.pi / 3)) (2 * Real.pi / 3) ⊆ Ioo (-Real.pi) Real.pi := fun t ht => by
  have := Real.pi_pos
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

theorem angular_of {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) : AngularTest fun t => sharp t * a t := by
  have h0 : ∀ t ∉ Icc (-(2 * Real.pi / 3)) (2 * Real.pi / 3), sharp t * a t = 0 := fun t ht => by
    rw [sharp_zero ht, zero_mul]
  have hs : tsupport (fun t => sharp t * a t) ⊆ Icc (-(2 * Real.pi / 3)) (2 * Real.pi / 3) :=
    closure_minimal (fun t ht => by_contra fun h => ht (h0 t h)) isClosed_Icc
  refine ⟨contDiff_iff_contDiffAt.2 fun t => ?_, isCompact_Icc.of_isClosed_subset
    (isClosed_tsupport _) hs, hs.trans arc_sub⟩
  by_cases ht : t ∈ Ioo (-Real.pi) Real.pi
  · refine (((share_smooth.comp cis_smooth).mul ha).contDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
    simp only [sharp, ite_eq_left hx]; rfl
  · have ht' : t ∉ Icc (-(2 * Real.pi / 3)) (2 * Real.pi / 3) := fun h => ht (arc_sub h)
    refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds ht'] with x hx using h0 x hx

theorem cis_add_period (t : ℝ) : cis (t + 2 * Real.pi) = cis t := by
  unfold cis
  push_cast
  rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

theorem cis_add_pi (t : ℝ) : cis (t + Real.pi) = -cis t := by
  unfold cis
  push_cast
  rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]

theorem integral_window (Q : ℂ → ℝ) (a : ℝ) :
    ∫ t in (0:ℝ)..2 * Real.pi, Q (cis t) = ∫ t in a..a + 2 * Real.pi, Q (cis t) := by
  have hp : Function.Periodic (fun t => Q (cis t)) (2 * Real.pi) := fun t => by
    simp only [cis_add_period]
  have := hp.intervalIntegral_add_eq 0 a
  rwa [zero_add] at this

theorem sharp_integral (Q : ℂ → ℝ) :
    ∫ t in (0:ℝ)..2 * Real.pi, share (cis t) * Q (cis t) = ∫ t, sharp t * Q (cis t) := by
  rw [integral_window (fun ζ => share ζ * Q ζ) (-Real.pi),
    show -Real.pi + 2 * Real.pi = Real.pi by ring,
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_Ioc_eq_integral_Ioo,
    ← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  by_cases ht : t ∈ Ioo (-Real.pi) Real.pi
  · simp only [indicator_of_mem ht, sharp, ite_eq_left ht]
  · simp only [indicator_of_notMem ht, sharp, ite_eq_right ht, zero_mul]

/-- **The circle integral as a sum of two angular tests.** -/
theorem integral_split {Q : ℂ → ℝ} (hQ : ContinuousOn Q (sphere 0 1)) :
    ∫ t in (0:ℝ)..2 * Real.pi, Q (cis t) =
      (∫ t, sharp t * Q (cis t)) + ∫ t, sharp t * Q (-cis t) := by
  have hs : ∀ t, cis t ∈ sphere (0:ℂ) 1 := fun t => by
    rw [mem_sphere_zero_iff_norm]; exact cis_norm t
  have hn : ∀ t, -cis t ∈ sphere (0:ℂ) 1 := fun t => by
    rw [mem_sphere_zero_iff_norm, norm_neg]; exact cis_norm t
  have h1 : Continuous fun t => Q (cis t) := hQ.comp_continuous cis_continuous hs
  have h1' : Continuous fun t => Q (-cis t) := hQ.comp_continuous cis_continuous.neg hn
  have h2 : Continuous fun t => share (cis t) := share_smooth.continuous.comp cis_continuous
  have h2' : Continuous fun t => share (-cis t) := share_smooth.continuous.comp cis_continuous.neg
  have h3 : ∫ t in (0:ℝ)..2 * Real.pi, share (-cis t) * Q (cis t) =
      ∫ t in (0:ℝ)..2 * Real.pi, share (cis t) * Q (-cis t) := by
    have h4 := intervalIntegral.integral_comp_add_right (a := 0) (b := 2 * Real.pi)
      (fun t => share (cis t) * Q (-cis t)) Real.pi
    simp only [cis_add_pi, neg_neg] at h4
    rw [h4, zero_add, integral_window (fun ζ => share ζ * Q (-ζ)) Real.pi]
    congr 1; ring
  have h5 := intervalIntegral.integral_add (μ := volume) (a := 0) (b := 2 * Real.pi)
    (f := fun t => share (cis t) * Q (cis t)) (g := fun t => share (-cis t) * Q (cis t))
    ((h2.mul h1).intervalIntegrable _ _) ((h2'.mul h1).intervalIntegrable _ _)
  rw [← sharp_integral Q, ← sharp_integral fun ζ => Q (-ζ), ← h3, ← h5]
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [← add_mul, share_add, one_mul]

theorem kernel_circle {z ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    poissonKernel 0 z ζ = (1 - ‖z‖ ^ 2) / ‖ζ - z‖ ^ 2 := by
  rw [poissonKernel_def]; simp [hζ]

theorem kernel_smooth {z : ℂ} (hz : ‖z‖ < 1) (σ : ℂ) (hσ : ‖σ‖ = 1) :
    ContDiff ℝ ∞ fun t => poissonKernel 0 z (σ * cis t) := by
  have hn : ∀ t, ‖σ * cis t‖ = 1 := fun t => by rw [norm_mul, hσ, cis_norm, one_mul]
  have h1 : (fun t => poissonKernel 0 z (σ * cis t)) =
      fun t => (1 - ‖z‖ ^ 2) / ‖σ * cis t - z‖ ^ 2 := funext fun t => kernel_circle (hn t)
  rw [h1]
  refine contDiff_const.div (((contDiff_const.mul cis_smooth).sub contDiff_const).norm_sq ℝ) fun t => ?_
  refine pow_ne_zero 2 (norm_ne_zero_iff.2 fun h => ?_)
  rw [sub_eq_zero] at h
  rw [← h, hn] at hz
  exact lt_irrefl _ hz

/-- The two angular tests of a Poisson kernel. -/
def half1 (z : ℂ) (t : ℝ) : ℝ := sharp t * poissonKernel 0 z (cis t)
def half2 (z : ℂ) (t : ℝ) : ℝ := sharp t * poissonKernel 0 z (-cis t)

theorem half1_test {z : ℂ} (hz : ‖z‖ < 1) : AngularTest (half1 z) := by
  have := angular_of (kernel_smooth hz 1 (by simp))
  simp only [one_mul] at this
  exact this

theorem half2_test {z : ℂ} (hz : ‖z‖ < 1) : AngularTest (half2 z) := by
  have := angular_of (kernel_smooth hz (-1) (by simp))
  simp only [neg_one_mul] at this
  exact this

/-- **The Poisson integral as a sum of two angular tests.** -/
theorem pois_split {G : ℂ → ℝ} (hG : Data G) {z : ℂ} (hz : ‖z‖ < 1) :
    pois G z = (2 * Real.pi)⁻¹ *
      ((∫ t, half1 z t * G (cis t)) + ∫ t, half2 z t * G (-cis t)) := by
  have hK : ContinuousOn (fun ζ => poissonKernel 0 z ζ * G ζ) (sphere 0 1) := by
    refine ContinuousOn.mul ?_ hG
    have h1 : ContinuousOn (fun ζ : ℂ => (1 - ‖z‖ ^ 2) / ‖ζ - z‖ ^ 2) (sphere 0 1) := by
      refine continuousOn_const.div (by fun_prop) fun ζ hζ => ?_
      refine pow_ne_zero 2 (norm_ne_zero_iff.2 fun h => ?_)
      rw [sub_eq_zero] at h
      rw [← h, mem_sphere_zero_iff_norm.1 hζ] at hz
      exact lt_irrefl _ hz
    exact h1.congr fun ζ hζ => kernel_circle (mem_sphere_zero_iff_norm.1 hζ)
  have h2 := integral_split hK
  unfold pois
  rw [Real.circleAverage_def, smul_eq_mul]
  congr 1
  have h3 : ∀ t, circleMap 0 1 t = cis t := fun t => by simp [circleMap, cis]
  simp only [h3, Pi.smul_apply', smul_eq_mul]
  rw [h2]
  simp only [half1, half2, mul_assoc]

end CriticalFK.P205
