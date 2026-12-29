import CriticalFK.P40ScaleBump
/-! Scale mollifiers, adapted from MatedCRTHarmonic/LQGCoord/ScaleBump. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set Metric TopologicalSpace
open scoped Distributions BoundedContinuousFunction Real
namespace CriticalFK.P40.Scale
open LQGMetric LQGMetric.CircleAvg LQGMetric.TestIntegral
section Fubini

variable (s : ℝ) (w : ℂ) (ρ : ℝ) (x : ℂ)

/-- the angular measure on `(0, 2π]` -/
abbrev μθS : Measure ℝ := volume.restrict (Ioc 0 (2 * π))

lemma circBumpS_eq_integral (y : ℂ) :
    circBumpS s w ρ y = (2 * π)⁻¹ * ∫ θ, bumpS s 0 (y - circleMap w ρ θ) ∂μθS := by
  rw [circBumpS_apply, Real.circleAverage_def, smul_eq_mul,
    intervalIntegral.integral_of_le (by positivity)]
  simp_rw [bumpS_eq_sub s _ y]

/-- the integrand `(θ, y) ↦ −log|x − y| ψ_s(y − w − ρ e^{iθ})` -/
def fubFS (p : ℝ × ℂ) : ℝ := -Real.log ‖x - p.2‖ * bumpS s 0 (p.2 - circleMap w ρ p.1)

/-- the integrand `(θ, t) ↦ ψ_s(t) (−log|w + ρ e^{iθ} − (x − t)|)` -/
def fubGS (p : ℝ × ℂ) : ℝ := bumpS s 0 p.2 * -Real.log ‖circleMap w ρ p.1 - (x - p.2)‖

lemma fubGS_eq (θ : ℝ) (t : ℂ) :
    fubGS s w ρ x (θ, t) = fubFS s w ρ x (θ, t + circleMap w ρ θ) := by
  simp only [fubGS, fubFS, add_sub_cancel_right]
  rw [mul_comm]
  congr 3
  rw [← norm_neg]
  congr 1
  ring

lemma measurable_fubFS : Measurable (fubFS s w ρ x) := by
  unfold fubFS
  have h1 : Continuous (bumpS s 0 : ℂ → ℝ) := (bumpS s 0).continuous
  have h2 : Continuous fun p : ℝ × ℂ => p.2 - circleMap w ρ p.1 :=
    continuous_snd.sub ((continuous_circleMap w ρ).comp continuous_fst)
  exact ((Real.measurable_log.comp (measurable_const.sub measurable_snd).norm).neg).mul
    (h1.comp h2).measurable

lemma measurable_fubGS : Measurable (fubGS s w ρ x) := by
  unfold fubGS
  have h1 : Continuous (bumpS s 0 : ℂ → ℝ) := (bumpS s 0).continuous
  have h2 : Continuous fun p : ℝ × ℂ => circleMap w ρ p.1 - (x - p.2) :=
    ((continuous_circleMap w ρ).comp continuous_fst).sub (continuous_const.sub continuous_snd)
  exact (h1.comp continuous_snd).measurable.mul (Real.measurable_log.comp h2.measurable.norm).neg

lemma integrable_fubFS : Integrable (fubFS s w ρ x) (μθS.prod volume) := by
  obtain ⟨M, hM⟩ := (bumpS s 0).continuous.bounded_above_of_compact_support
    (bumpS s 0).hasCompactSupport
  set B := closedBall w (|ρ| + |s|)
  set b : ℂ → ℝ := fun y => M * (B.indicator (fun y => ‖x - y‖) y + logBallFun (x - y))
  have hb : Integrable b := by
    refine Integrable.const_mul (Integrable.add ?_ (integrable_logBallFun.comp_sub_left x)) M
    rw [integrable_indicator_iff measurableSet_closedBall]
    exact (continuous_const.sub continuous_id).norm.continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)
  refine Integrable.mono' (hb.comp_snd μθS) (measurable_fubFS s w ρ x).aestronglyMeasurable
    (Eventually.of_forall fun p => ?_)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  simp only [fubFS, b, norm_mul, norm_neg]
  by_cases hp : ‖p.2 - circleMap w ρ p.1‖ < |s|
  · have hpB : p.2 ∈ B := by
      have h2 : dist (circleMap w ρ p.1) w = |ρ| := by
        simp [dist_eq_norm, circleMap_sub_center]
      have h3 : dist p.2 (circleMap w ρ p.1) < |s| := by rw [dist_eq_norm]; exact hp
      rw [mem_closedBall]
      linarith [dist_triangle p.2 (circleMap w ρ p.1) w]
    rw [indicator_of_mem hpB, mul_comm]
    refine mul_le_mul (hM _) ?_ (norm_nonneg _) hM0
    rw [Real.norm_eq_abs]
    exact abs_log_norm_le (x - p.2)
  · rw [bumpS_eq_zero s (by rw [dist_zero_right]; linarith), norm_zero, mul_zero]
    have : 0 ≤ B.indicator (fun y => ‖x - y‖) p.2 + logBallFun (x - p.2) :=
      add_nonneg (indicator_nonneg (fun _ _ => norm_nonneg _) _) (logBallFun_nonneg _)
    positivity

lemma integrable_fubGS : Integrable (fubGS s w ρ x) (μθS.prod volume) := by
  have hF := integrable_fubFS s w ρ x
  rw [integrable_prod_iff (measurable_fubGS s w ρ x).aestronglyMeasurable]
  constructor
  · filter_upwards [hF.prod_right_ae] with θ hθ
    have := hθ.comp_add_right (circleMap w ρ θ)
    refine this.congr (Eventually.of_forall fun t => ?_)
    simp only [fubGS_eq]
  · refine hF.integral_norm_prod_left.congr (Eventually.of_forall fun θ => ?_)
    simp only
    rw [← integral_add_right_eq_self (fun y => ‖fubFS s w ρ x (θ, y)‖) (circleMap w ρ θ)]
    simp only [fubGS_eq]

/-- **The log potential of `circBumpS`:** `logPot Φ x = −∫ ψ_s(t) g_{w,ρ}(x − t) dt`. -/
theorem logPot_circBumpS :
    logPot (circBumpS s w ρ) x = -∫ t, bumpS s 0 t * circLog w ρ (x - t) := by
  have e1 : logPot (circBumpS s w ρ) x =
      (2 * π)⁻¹ * ∫ y, ∫ θ, fubFS s w ρ x (θ, y) ∂μθS := by
    rw [logPot, ← integral_const_mul]
    congr 1
    funext y
    rw [circBumpS_eq_integral, mul_left_comm, ← integral_const_mul]
    rfl
  have e2 : ∫ y, ∫ θ, fubFS s w ρ x (θ, y) ∂μθS = ∫ θ, (∫ t, fubGS s w ρ x (θ, t)) ∂μθS := by
    rw [← integral_integral_swap (f := fun θ y => fubFS s w ρ x (θ, y))
      (integrable_fubFS s w ρ x)]
    refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
    simp only
    rw [← integral_add_right_eq_self (fun y => fubFS s w ρ x (θ, y)) (circleMap w ρ θ)]
    simp only [fubGS_eq]
  have e3 : ∫ θ, (∫ t, fubGS s w ρ x (θ, t)) ∂μθS = ∫ t, ∫ θ, fubGS s w ρ x (θ, t) ∂μθS :=
    integral_integral_swap (f := fun θ t => fubGS s w ρ x (θ, t)) (integrable_fubGS s w ρ x)
  rw [e1, e2, e3, ← integral_const_mul, ← integral_neg]
  congr 1
  funext t
  simp only [fubGS, circLog, Real.circleAverage_def, smul_eq_mul,
    intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π)]
  rw [integral_const_mul, integral_neg]
  ring

end Fubini

/-- **Scaled form:** `logPot (circBumpS s w ρ) x = −∫ ψ₀(v) g_{w,ρ}(x − s v) dv` for `s > 0`. -/
theorem logPot_circBumpS' {s : ℝ} (hs : 0 < s) (w : ℂ) (ρ : ℝ) (x : ℂ) :
    logPot (circBumpS s w ρ) x = -∫ v, psi0 v * circLog w ρ (x - (s : ℂ) * v) := by
  rw [logPot_circBumpS, integral_eq_affine _ hs 0]
  congr 1
  rw [← integral_const_mul]
  congr 1
  funext v
  rw [bumpS_apply hs.ne', add_zero, sub_zero, Complex.real_smul]
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  rw [mul_div_cancel_left₀ _ hs']
  field_simp

lemma continuous_circLog' {ρ : ℝ} (hρ : 0 < ρ) (w : ℂ) : Continuous (circLog w ρ) := by
  have : circLog w ρ = fun u => Real.log ρ + Real.posLog (ρ⁻¹ * ‖w - u‖) :=
    funext fun u => circLog_eq hρ.ne' w u
  rw [this]
  fun_prop

/-- **Lipschitz bound for the log potentials.** -/
theorem abs_logPot_circBumpS_sub_le {s s' ρ ρ' : ℝ} (hs : 0 < s) (hs' : 0 < s') (hρ : 0 < ρ)
    (hρ' : 0 < ρ') (w w' x : ℂ) :
    |logPot (circBumpS s w ρ) x - logPot (circBumpS s' w' ρ') x| ≤
      (|s - s'| + |ρ - ρ'| + ‖w - w'‖) / min ρ ρ' := by
  rw [logPot_circBumpS' hs, logPot_circBumpS' hs']
  have hc1 : Continuous fun v : ℂ => circLog w ρ (x - (s : ℂ) * v) :=
    (continuous_circLog' hρ w).comp (continuous_const.sub (continuous_const.mul continuous_id))
  have hc2 : Continuous fun v : ℂ => circLog w' ρ' (x - (s' : ℂ) * v) :=
    (continuous_circLog' hρ' w').comp (continuous_const.sub (continuous_const.mul continuous_id))
  have hi1 : Integrable fun v => psi0 v * circLog w ρ (x - (s : ℂ) * v) :=
    (psi0.continuous.mul hc1).integrable_of_hasCompactSupport psi0.hasCompactSupport.mul_right
  have hi2 : Integrable fun v => psi0 v * circLog w' ρ' (x - (s' : ℂ) * v) :=
    (psi0.continuous.mul hc2).integrable_of_hasCompactSupport psi0.hasCompactSupport.mul_right
  have hm : 0 < min ρ ρ' := lt_min hρ hρ'
  set c := (|s - s'| + |ρ - ρ'| + ‖w - w'‖) / min ρ ρ'
  have e : -(∫ v, psi0 v * circLog w ρ (x - (s : ℂ) * v)) -
      -(∫ v, psi0 v * circLog w' ρ' (x - (s' : ℂ) * v)) =
      ∫ v, psi0 v * (circLog w' ρ' (x - (s' : ℂ) * v) - circLog w ρ (x - (s : ℂ) * v)) := by
    simp_rw [mul_sub]
    rw [integral_sub hi2 hi1]
    ring
  rw [e, ← Real.norm_eq_abs]
  have hb : ∀ v, ‖psi0 v * (circLog w' ρ' (x - (s' : ℂ) * v) - circLog w ρ (x - (s : ℂ) * v))‖ ≤
      psi0 v * c := by
    intro v
    rw [norm_mul, Real.norm_of_nonneg (psi0_nonneg v)]
    by_cases hv : ‖v‖ < 1
    · refine mul_le_mul_of_nonneg_left ?_ (psi0_nonneg v)
      rw [Real.norm_eq_abs]
      have h1 := abs_circLog_sub_circLog_le hρ hρ' w w' (x - (s' : ℂ) * v)
      have h2 := abs_circLog_sub_le hρ w (x - (s' : ℂ) * v) (x - (s : ℂ) * v)
      have h3 : ‖(x - (s' : ℂ) * v) - (x - (s : ℂ) * v)‖ ≤ |s - s'| := by
        rw [show (x - (s' : ℂ) * v) - (x - (s : ℂ) * v) = ((s - s' : ℝ) : ℂ) * v by
          push_cast; ring, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) hv.le
      have h4 : ‖(x - (s' : ℂ) * v) - (x - (s : ℂ) * v)‖ / ρ ≤ |s - s'| / min ρ ρ' :=
        div_le_div₀ (abs_nonneg _) h3 hm (min_le_left _ _)
      have h5 : (|ρ - ρ'| + ‖w - w'‖) / min ρ ρ' + |s - s'| / min ρ ρ' = c := by
        simp only [c]; ring
      calc |circLog w' ρ' (x - (s' : ℂ) * v) - circLog w ρ (x - (s : ℂ) * v)|
          ≤ |circLog w' ρ' (x - (s' : ℂ) * v) - circLog w ρ (x - (s' : ℂ) * v)| +
            |circLog w ρ (x - (s' : ℂ) * v) - circLog w ρ (x - (s : ℂ) * v)| :=
            abs_sub_le _ _ _
        _ ≤ (|ρ - ρ'| + ‖w - w'‖) / min ρ ρ' + |s - s'| / min ρ ρ' := by
            exact add_le_add h1 (h2.trans h4)
        _ = c := h5
    · rw [psi0_eq_zero (not_lt.mp hv), zero_mul, zero_mul]
  refine (norm_integral_le_of_norm_le ((integrable_testC _).mul_const _)
    (Eventually.of_forall hb)).trans (le_of_eq ?_)
  rw [integral_mul_const, integral_psi0, one_mul]

/-- `circBumpS s w ρ − circBumpS s' w' ρ'`, a mean-zero test function (`s, s' > 0`). -/
def circDiffS (s : ℝ) (w : ℂ) (ρ : ℝ) (s' : ℝ) (w' : ℂ) (ρ' : ℝ) (hs : 0 < s) (hs' : 0 < s') :
    TestC0 :=
  ⟨circBumpS s w ρ - circBumpS s' w' ρ', by
    show ∫ x, (circBumpS s w ρ x - circBumpS s' w' ρ' x) = 0
    rw [integral_sub (integrable_testC _) (integrable_testC _), integral_circBumpS hs,
      integral_circBumpS hs', sub_self]⟩

/-- **Variance bound:** `logCov D D ≤ 2 (|s − s'| + |ρ − ρ'| + ‖w − w'‖)/min ρ ρ'`. -/
theorem logCov_circDiffS_le {s s' ρ ρ' : ℝ} (hs : 0 < s) (hs' : 0 < s') (hρ : 0 < ρ)
    (hρ' : 0 < ρ') (w w' : ℂ) :
    logCov (circDiffS s w ρ s' w' ρ' hs hs').1 (circDiffS s w ρ s' w' ρ' hs hs').1 ≤
      2 * ((|s - s'| + |ρ - ρ'| + ‖w - w'‖) / min ρ ρ') := by
  set D := circDiffS s w ρ s' w' ρ' hs hs'
  set c := (|s - s'| + |ρ - ρ'| + ‖w - w'‖) / min ρ ρ'
  rw [logCov_eq_integral_logPot]
  have hD : ∀ x, |D.1 x| ≤ circBumpS s w ρ x + circBumpS s' w' ρ' x := by
    intro x
    show |circBumpS s w ρ x - circBumpS s' w' ρ' x| ≤ _
    refine (abs_sub _ _).trans (le_of_eq ?_)
    rw [abs_of_nonneg (circBumpS_nonneg _ _ _ _), abs_of_nonneg (circBumpS_nonneg _ _ _ _)]
  have hP : ∀ x, |logPot D.1 x| ≤ c := by
    intro x
    show |logPot (⇑(circBumpS s w ρ - circBumpS s' w' ρ')) x| ≤ c
    rw [logPot_sub]
    exact abs_logPot_circBumpS_sub_le hs hs' hρ hρ' w w' x
  have hb : ∀ x, ‖D.1 x * logPot D.1 x‖ ≤ (circBumpS s w ρ x + circBumpS s' w' ρ' x) * c := by
    intro x
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul (hD x) (hP x) (abs_nonneg _)
      (add_nonneg (circBumpS_nonneg _ _ _ _) (circBumpS_nonneg _ _ _ _))
  have hint : Integrable fun x => (circBumpS s w ρ x + circBumpS s' w' ρ' x) * c :=
    ((integrable_testC _).add (integrable_testC _)).mul_const c
  have := (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans
    (norm_integral_le_of_norm_le hint (Eventually.of_forall hb)))
  refine this.trans (le_of_eq ?_)
  rw [integral_mul_const, integral_add (integrable_testC _) (integrable_testC _),
    integral_circBumpS hs, integral_circBumpS hs']
  ring


end CriticalFK.P40.Scale
