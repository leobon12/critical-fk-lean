import CriticalFK.P356Zoom

/-! The covariance of two zoomed fields at different points tends to zero, uniformly along the
mollified circle averages; hence the waves of the two fields decorrelate. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open LQGMetric (TestC TestC0 logCov testAffinePull)
open scoped ENNReal NNReal Classical
namespace CriticalFK.P356

theorem gauss_cos (v : ℝ≥0) (c : ℝ) :
    ∫ x, Real.cos (x + c) ∂gaussianReal 0 v = Real.cos c * Real.exp (-(v : ℝ) / 2) := by
  have h1 : ∫ x : ℝ, Complex.exp ((x + c : ℝ) * Complex.I) ∂gaussianReal 0 v =
      Complex.exp (c * Complex.I) * Complex.exp (((-(v : ℝ) / 2 : ℝ) : ℂ)) := by
    have h2 := charFun_gaussianReal (μ := 0) (v := v) 1
    rw [charFun_apply_real] at h2
    have h3 : ∀ x : ℝ, Complex.exp ((x + c : ℝ) * Complex.I) =
        Complex.exp (c * Complex.I) * Complex.exp ((1 : ℝ) * x * Complex.I) := fun x => by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    simp_rw [h3]
    rw [integral_const_mul, h2]
    congr 2
    push_cast; ring
  have hi : Integrable (fun x : ℝ => Complex.exp ((x + c : ℝ) * Complex.I)) (gaussianReal 0 v) := by
    refine Integrable.of_bound (by fun_prop : Continuous _).aestronglyMeasurable 1
      (ae_of_all _ fun x => ?_)
    rw [Complex.norm_exp_ofReal_mul_I]
  have h4 := congrArg Complex.re h1
  rw [← Complex.ofReal_exp, Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re] at h4
  rw [← h4, ← RCLike.re_eq_complex_re, ← integral_re hi]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  exact (Complex.exp_ofReal_mul_I_re _).symm

theorem ev_meas (p : TestC) : Measurable fun h : PlaneField => h p :=
  LQGMetric.measurable_distOn_apply p

theorem mean_cos (p : TestC) (hp : ∫ z, p z = 0) (c : ℝ) :
    ∫ h, Real.cos (h p + c) ∂S01.wholePlaneLaw = Real.cos c * Real.exp (-logCov p p / 2) := by
  have h0 := Lib.N76_1LogCov.logCov_self_nonneg p hp
  have h1 := gauss_cos (logCov p p).toNNReal c
  rw [← P40.wholePlane_neutral_law p hp, integral_map (ev_meas p).aemeasurable
    (by fun_prop : Continuous fun x : ℝ => Real.cos (x + c)).aestronglyMeasurable,
    Real.coe_toNNReal _ h0] at h1
  exact h1

theorem logCov_add (p q : TestC) (hp : ∫ z, p z = 0) (hq : ∫ z, q z = 0) :
    logCov ⇑(p + q) ⇑(p + q) = logCov p p + 2 * logCov p q + logCov q q := by
  have hP := P52.wholePlane_probability
  have hh := P40.wholePlaneLaw_normalized.1
  have hi : ∀ r : TestC, Integrable (fun z => r z) := fun r =>
    r.continuous.integrable_of_hasCompactSupport r.hasCompactSupport
  have hpq : ∫ z, (p + q) z = 0 := by
    show ∫ z, (p z + q z) = 0
    rw [integral_add (hi p) (hi q), hp, hq, add_zero]
  let P0 : TestC0 := ⟨p, hp⟩
  let Q0 : TestC0 := ⟨q, hq⟩
  let S0 : TestC0 := ⟨p + q, hpq⟩
  have m : ∀ r : TestC0, MemLp (fun h : PlaneField => h r.1) 2 S01.wholePlaneLaw := fun r =>
    (hh.gaussian.hasGaussianLaw_eval r).memLp_two
  have e : ∀ r : TestC0, Var[fun h : PlaneField => h r.1; S01.wholePlaneLaw] = logCov r.1 r.1 :=
    fun r => by
      rw [← covariance_self (ev_meas r.1).aemeasurable]; exact hh.covariance_eq r r
  have h1 := variance_add (m P0) (m Q0)
  have h2 : (fun h : PlaneField => h P0.1) + (fun h : PlaneField => h Q0.1) =
      fun h : PlaneField => h S0.1 := by
    funext h; exact (map_add h p q).symm
  rw [h2, e, e, e] at h1
  have h3 : cov[fun h : PlaneField => h P0.1, fun h : PlaneField => h Q0.1; S01.wholePlaneLaw] =
    logCov p q := hh.covariance_eq P0 Q0
  rw [h3] at h1
  exact h1

/-- Two neutral pairings with a small covariance: the waves almost factorize. -/
theorem two_waves (p q : TestC) (hp : ∫ z, p z = 0) (hq : ∫ z, q z = 0) (a b K : ℝ)
    (hK : |logCov p q| ≤ K) :
    |∫ h, Real.cos (h p + a) * Real.cos (h q + b) ∂S01.wholePlaneLaw -
      (∫ h, Real.cos (h p + a) ∂S01.wholePlaneLaw) * ∫ h, Real.cos (h q + b) ∂S01.wholePlaneLaw|
      ≤ Real.exp K - 1 := by
  have hP := P52.wholePlane_probability
  have hq' : ∫ z, (-q) z = 0 := by
    show ∫ z, -(q z) = 0
    rw [integral_neg, hq, neg_zero]
  have hi : ∀ r : TestC, Integrable (fun z => r z) := fun r =>
    r.continuous.integrable_of_hasCompactSupport r.hasCompactSupport
  have hs : ∀ r : TestC, ∫ z, r z = 0 → ∫ z, (p + r) z = 0 := fun r hr => by
    show ∫ z, (p z + r z) = 0
    rw [integral_add (hi p) (hi r), hp, hr, add_zero]
  have hc : ∀ (r : TestC) (c : ℝ),
      Integrable (fun h : PlaneField => Real.cos (h r + c)) S01.wholePlaneLaw := fun r c =>
    Integrable.of_bound (Real.measurable_cos.comp ((ev_meas r).add_const c)).aestronglyMeasurable
      1 (ae_of_all _ fun h => Real.abs_cos_le_one _)
  have n1 : logCov p ⇑(-q) = -logCov p q := by
    unfold logCov
    rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    show ∫ y, p x * -Real.log ‖x - y‖ * -(q y) = -∫ y, p x * -Real.log ‖x - y‖ * q y
    rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    ring
  have n2 : logCov ⇑(-q) ⇑(-q) = logCov q q := by
    unfold logCov
    refine integral_congr_ae (ae_of_all _ fun x => integral_congr_ae (ae_of_all _ fun y => ?_))
    show -(q x) * -Real.log ‖x - y‖ * -(q y) = _
    ring
  have e0 : ∀ A B : ℝ, Real.cos A * Real.cos B =
      (Real.cos (A + B) + Real.cos (A - B)) / 2 := fun A B => by
    rw [Real.cos_add, Real.cos_sub]; ring
  have e1 : ∀ h : PlaneField, Real.cos (h p + a) * Real.cos (h q + b) =
      (Real.cos (h (p + q) + (a + b)) + Real.cos (h (p + -q) + (a - b))) / 2 := fun h => by
    rw [map_add, map_add, map_neg,
      show h p + h q + (a + b) = (h p + a) + (h q + b) by ring,
      show h p + -h q + (a - b) = (h p + a) - (h q + b) by ring]
    exact e0 _ _
  simp_rw [e1]
  rw [integral_div, integral_add (hc _ _) (hc _ _), mean_cos _ (hs q hq), mean_cos _ (hs _ hq'),
    mean_cos _ hp, mean_cos _ hq, logCov_add _ _ hp hq, logCov_add _ _ hp hq', n1, n2]
  set s := logCov p p
  set t := logCov q q
  set k := logCov p q
  have hst : 0 ≤ s + t := add_nonneg (Lib.N76_1LogCov.logCov_self_nonneg p hp)
    (Lib.N76_1LogCov.logCov_self_nonneg q hq)
  have f1 : Real.exp (-(s + 2 * k + t) / 2) = Real.exp (-(s + t) / 2) * Real.exp (-k) := by
    rw [← Real.exp_add]; congr 1; ring
  have f2 : Real.exp (-(s + 2 * -k + t) / 2) = Real.exp (-(s + t) / 2) * Real.exp k := by
    rw [← Real.exp_add]; congr 1; ring
  have f3 : Real.exp (-s / 2) * Real.exp (-t / 2) = Real.exp (-(s + t) / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have g : ∀ u : ℝ, |u| ≤ K → |Real.exp u - 1| ≤ Real.exp K - 1 := fun u hu => by
    obtain ⟨h1, h2⟩ := abs_le.1 hu
    have h3 := Real.exp_le_exp.2 h2
    rw [abs_le]
    refine ⟨?_, by linarith⟩
    have h4 := Real.add_one_le_exp u
    have h5 := Real.add_one_le_exp K
    linarith
  have hE : Real.exp (-(s + t) / 2) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hE0 := (Real.exp_pos (-(s + t) / 2)).le
  have key : (Real.cos (a + b) * Real.exp (-(s + 2 * k + t) / 2) +
        Real.cos (a - b) * Real.exp (-(s + 2 * -k + t) / 2)) / 2 -
      Real.cos a * Real.exp (-s / 2) * (Real.cos b * Real.exp (-t / 2)) =
      Real.exp (-(s + t) / 2) * ((Real.cos (a + b) * (Real.exp (-k) - 1) +
        Real.cos (a - b) * (Real.exp k - 1)) / 2) := by
    rw [f1, f2, show Real.cos a * Real.exp (-s / 2) * (Real.cos b * Real.exp (-t / 2)) =
      Real.cos a * Real.cos b * (Real.exp (-s / 2) * Real.exp (-t / 2)) by ring, f3,
      Real.cos_add, Real.cos_sub]
    ring
  rw [key, abs_mul, abs_of_nonneg hE0]
  have j1 : |Real.cos (a + b) * (Real.exp (-k) - 1)| ≤ Real.exp K - 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans
      (g _ (by rwa [abs_neg]))
  have j2 : |Real.cos (a - b) * (Real.exp k - 1)| ≤ Real.exp K - 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans (g _ hK)
  have j3 : |(Real.cos (a + b) * (Real.exp (-k) - 1) +
      Real.cos (a - b) * (Real.exp k - 1)) / 2| ≤ Real.exp K - 1 := by
    rw [abs_div, abs_two]
    linarith [abs_add_le (Real.cos (a + b) * (Real.exp (-k) - 1))
      (Real.cos (a - b) * (Real.exp k - 1))]
  exact (mul_le_of_le_one_left (abs_nonneg _) hE).trans j3

/-- The logarithm is almost constant on two small separated disks. -/
theorem log_osc {x y z w : ℂ} {η d : ℝ} (hd : 0 < d) (hxy : dist x y = d) (h8 : 8 * η ≤ d)
    (hz : dist z x ≤ 2 * η) (hw : dist w y ≤ 2 * η) :
    |-Real.log ‖z - w‖ + Real.log d| ≤ 8 * η / d := by
  have h1 : |‖z - w‖ - d| ≤ 4 * η := by
    rw [← dist_eq_norm, ← hxy, abs_le]
    have a1 := dist_triangle4 z x y w
    have a2 := dist_triangle4 x z w y
    rw [dist_comm y w] at a1
    rw [dist_comm x z] at a2
    constructor <;> linarith
  obtain ⟨l, u⟩ := abs_le.1 h1
  have hpos : 0 < ‖z - w‖ := by linarith
  have h2 := Real.log_le_sub_one_of_pos (div_pos hpos hd)
  have h3 := Real.log_le_sub_one_of_pos (div_pos hd hpos)
  rw [Real.log_div hpos.ne' hd.ne'] at h2
  rw [Real.log_div hd.ne' hpos.ne'] at h3
  have h4 : ‖z - w‖ / d - 1 ≤ 8 * η / d := by
    rw [div_sub_one hd.ne']; gcongr; linarith
  have h5 : d / ‖z - w‖ - 1 ≤ 8 * η / d := by
    rw [div_sub_one hpos.ne', div_le_div_iff₀ hpos hd]
    nlinarith
  rw [abs_le]; constructor <;> linarith

theorem cov_bound {x y : ℂ} {η d A B : ℝ} (hd : 0 < d) (hxy : dist x y = d) (h8 : 8 * η ≤ d)
    (hη : 0 ≤ η) (p q : TestC) (hp : ∀ z, 2 * η < dist z x → p z = 0)
    (hq : ∀ z, 2 * η < dist z y → q z = 0) (hq0 : ∫ z, q z = 0) (hA : ∫ z, |p z| ≤ A)
    (hB : ∫ z, |q z| ≤ B) : |logCov p q| ≤ 8 * η / d * (A * B) := by
  have hi : ∀ r : TestC, Integrable (fun z => r z) := fun r =>
    r.continuous.integrable_of_hasCompactSupport r.hasCompactSupport
  have hB0 : 0 ≤ ∫ z, |q z| := integral_nonneg fun _ => abs_nonneg _
  have hA0 : 0 ≤ ∫ z, |p z| := integral_nonneg fun _ => abs_nonneg _
  have hk : 0 ≤ 8 * η / d := by positivity
  have h1 : ∀ z, |∫ w, p z * (-Real.log ‖z - w‖) * q w| ≤ |p z| * (8 * η / d * ∫ w, |q w|) := by
    intro z
    by_cases hz : 2 * η < dist z x
    · simp [hp z hz]
    have hbd : ∀ w, ‖(-Real.log ‖z - w‖ + Real.log d) * q w‖ ≤ 8 * η / d * |q w| := fun w => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      by_cases hw : 2 * η < dist w y
      · simp [hq w hw]
      · exact mul_le_mul_of_nonneg_right (log_osc hd hxy h8 (not_lt.1 hz) (not_lt.1 hw))
          (abs_nonneg _)
    have hmeas : Measurable fun w => (-Real.log ‖z - w‖ + Real.log d) * q w :=
      ((Real.measurable_log.comp (measurable_const.sub measurable_id).norm).neg.add_const _).mul
        q.continuous.measurable
    have hint : Integrable fun w => (-Real.log ‖z - w‖ + Real.log d) * q w :=
      Integrable.mono' ((hi q).abs.const_mul _) hmeas.aestronglyMeasurable (ae_of_all _ hbd)
    have e : ∫ w, p z * (-Real.log ‖z - w‖) * q w =
        p z * ∫ w, (-Real.log ‖z - w‖ + Real.log d) * q w := by
      have e1 : ∀ w, p z * (-Real.log ‖z - w‖) * q w =
          p z * ((-Real.log ‖z - w‖ + Real.log d) * q w) - p z * Real.log d * q w := fun w => by ring
      simp_rw [e1]
      rw [integral_sub (hint.const_mul _) ((hi q).const_mul _), integral_const_mul,
        integral_const_mul, hq0, mul_zero, sub_zero]
    rw [e, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [← integral_const_mul]
    exact norm_integral_le_of_norm_le ((hi q).abs.const_mul _) (ae_of_all _ hbd)
  have h2 : |logCov p q| ≤ ∫ z, |p z| * (8 * η / d * ∫ w, |q w|) := by
    rw [logCov, ← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le ((hi p).abs.mul_const _) (ae_of_all _ h1)
  calc |logCov p q| ≤ ∫ z, |p z| * (8 * η / d * ∫ w, |q w|) := h2
    _ = (∫ z, |p z|) * (8 * η / d * ∫ w, |q w|) := integral_mul_const _ _
    _ ≤ A * (8 * η / d * B) := by gcongr; exact hA0.trans hA
    _ = _ := by ring

end CriticalFK.P356
