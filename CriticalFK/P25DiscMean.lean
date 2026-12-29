import CriticalFK.P25Disc
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

/-! P25: Poisson integrals over a circle: positivity, mean one, the power bound. -/
noncomputable section
open Set Filter Topology Metric Complex Real MeasureTheory
namespace CriticalFK.P25.Disc

theorem poisson_continuousOn {r : ℝ} {x : ℂ} (hx : ‖x‖ < r) :
    ContinuousOn (poissonKernel 0 x) (sphere 0 |r|) := by
  have hr : 0 < r := (norm_nonneg x).trans_lt hx
  change ContinuousOn (fun z : ℂ => (‖z - 0‖ ^ 2 - ‖x - 0‖ ^ 2) / ‖(z - 0) - (x - 0)‖ ^ 2) _
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz => ?_
  have : z ≠ x := by
    rintro rfl
    rw [mem_sphere_zero_iff_norm, abs_of_pos hr] at hz
    linarith
  simpa [sub_eq_zero] using this

theorem poisson_nonneg {r : ℝ} {x z : ℂ} (hx : ‖x‖ < r) (hz : z ∈ sphere (0 : ℂ) |r|) :
    0 ≤ poissonKernel 0 x z := by
  have hr : 0 < r := (norm_nonneg x).trans_lt hx
  rw [mem_sphere_zero_iff_norm, abs_of_pos hr] at hz
  simp only [poissonKernel, sub_zero, hz]
  have : 0 ≤ r ^ 2 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  positivity

/-- The Poisson integral of a real function over the circle of radius `r`. -/
def pois (r : ℝ) (g : ℂ → ℝ) (x : ℂ) : ℝ := circleAverage (fun z => poissonKernel 0 x z * g z) 0 r

theorem pois_int {r : ℝ} {x : ℂ} (hx : ‖x‖ < r) {g : ℂ → ℝ} (hg : ContinuousOn g (sphere 0 |r|)) :
    CircleIntegrable (fun z => poissonKernel 0 x z * g z) 0 r :=
  ((poisson_continuousOn hx).mul hg).circleIntegrable'

theorem pois_mono {r : ℝ} {x : ℂ} (hx : ‖x‖ < r) {f g : ℂ → ℝ} (hf : ContinuousOn f (sphere 0 |r|))
    (hg : ContinuousOn g (sphere 0 |r|)) (h : ∀ z ∈ sphere (0 : ℂ) |r|, f z ≤ g z) :
    pois r f x ≤ pois r g x :=
  circleAverage_mono (pois_int hx hf) (pois_int hx hg) fun z hz =>
    mul_le_mul_of_nonneg_left (h z hz) (poisson_nonneg hx hz)

theorem pois_const {r : ℝ} {x : ℂ} (hx : ‖x‖ < r) (c : ℝ) : pois r (fun _ => c) x = c := by
  have h := InnerProductSpace.HarmonicOnNhd.circleAverage_poissonKernel_smul (c := (0 : ℂ))
    (R := r) (w := x) (f := fun _ : ℂ => c) (fun z _ => InnerProductSpace.harmonicAt_const c)
    (by simpa using hx)
  exact h

theorem pois_add {r : ℝ} {x : ℂ} (hx : ‖x‖ < r) {f g : ℂ → ℝ} (hf : ContinuousOn f (sphere 0 |r|))
    (hg : ContinuousOn g (sphere 0 |r|)) :
    pois r (fun z => f z + g z) x = pois r f x + pois r g x := by
  simp only [pois, mul_add]
  exact circleAverage_fun_add (pois_int hx hf) (pois_int hx hg)

theorem pois_sub {r : ℝ} {x : ℂ} (hx : ‖x‖ < r) {f g : ℂ → ℝ} (hf : ContinuousOn f (sphere 0 |r|))
    (hg : ContinuousOn g (sphere 0 |r|)) :
    pois r (fun z => f z - g z) x = pois r f x - pois r g x := by
  simp only [pois, mul_sub]
  exact circleAverage_fun_sub (pois_int hx hf) (pois_int hx hg)

theorem pois_mul {r : ℝ} {x : ℂ} (c : ℝ) (f : ℂ → ℝ) :
    pois r (fun z => c * f z) x = c * pois r f x := by
  have h := circleAverage_fun_smul (c := (0 : ℂ)) (R := r) (a := c)
    (f := fun z => poissonKernel 0 x z * f z)
  simp only [smul_eq_mul] at h
  simp only [pois, ← h]
  congr 1; ext z; ring

/-- The square of the modulus of a holomorphic function lies below its Poisson integral. -/
theorem sq_le_pois {r : ℝ} {x : ℂ} (hx : ‖x‖ < r) {f : ℂ → ℂ}
    (hf : DiffContOnCl ℂ f (ball 0 r)) : ‖f x‖ ^ 2 ≤ pois r (fun z => ‖f z‖ ^ 2) x := by
  have hr : 0 < r := (norm_nonneg x).trans_lt hx
  have h := DiffContOnCl.circleAverage_poissonKernel_smul (c := (0 : ℂ)) (w := x)
    (hf.smul hf) (by simpa using hx)
  have hc : ContinuousOn f (sphere 0 |r|) := by
    rw [abs_of_pos hr]
    exact hf.continuousOn_ball.mono sphere_subset_closedBall
  have h2 : ‖f x‖ ^ 2 = ‖circleAverage (fun z => ((poissonKernel 0 x z : ℝ) : ℂ) * (f z * f z)) 0 r‖ := by
    have e : (fun z => ((poissonKernel 0 x z : ℝ) : ℂ) * (f z * f z)) =
        poissonKernel 0 x • fun z => f z • f z := by
      ext z; simp
    rw [e]
    refine Eq.trans ?_ (congrArg norm h).symm
    simp [pow_two]
  rw [h2, circleAverage_def, pois, circleAverage_def, norm_smul,
    Real.norm_of_nonneg (by positivity), smul_eq_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (intervalIntegral.norm_integral_le_integral_norm (by positivity)).trans (le_of_eq ?_)
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have hz : circleMap 0 r θ ∈ sphere (0 : ℂ) |r| := circleMap_mem_sphere' 0 r θ
  have hp := poisson_nonneg hx hz
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hp, pow_two]

/-- The Poisson integral at the centre is the mean. -/
theorem pois_zero {r : ℝ} (hr : 0 < r) (g : ℂ → ℝ) : pois r g 0 = circleAverage g 0 r := by
  refine circleAverage_congr_sphere fun z hz => ?_
  rw [mem_sphere_zero_iff_norm, abs_of_pos hr] at hz
  have : poissonKernel 0 0 z = 1 := by
    simp only [poissonKernel, sub_zero, norm_zero, hz]
    field_simp; ring
  simp only [this, one_mul]

/-- The Poisson integral is harmonic in the disc. -/
theorem pois_harmonic {r : ℝ} {g : ℂ → ℝ} (hg : ContinuousOn g (sphere 0 |r|)) :
    InnerProductSpace.HarmonicOnNhd (pois r g) (ball 0 r) := by
  intro x hx
  have hr : 0 < r := pos_of_mem_ball hx
  have h1 := analyticOnNhd_circleAverage_herglotzRieszKernel_smul (f := fun z => (g z : ℂ))
    (R := r) (Complex.continuous_ofReal.comp_continuousOn hg).circleIntegrable'
  have hns : ∀ y ∈ ball (0 : ℂ) r, y ∈ (sphere (0 : ℂ) |r|)ᶜ := fun y hy h => by
    rw [mem_sphere_zero_iff_norm, abs_of_pos hr] at h
    rw [mem_ball_zero_iff] at hy
    exact hy.ne h
  have h2 := AnalyticAt.harmonicAt_re (h1 x (hns x hx))
  refine (InnerProductSpace.harmonicAt_congr_nhds ?_).1 h2
  filter_upwards [isOpen_ball.mem_nhds hx] with y hy
  rw [re_circleAverage_herglotzRieszKernel_smul hg.circleIntegrable' (hns y hy)]
  simp only [pois, poissonKernel_eq_re_herglotzRieszKernel, Function.comp_apply]
  rfl

end CriticalFK.P25.Disc
