import CriticalFK.P30SC1
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.Convex.StrictConvexSpace

/-! P30: the integral `F c z = ∫₀¹ z den c (t z) dt`: continuous on the closed disc, jointly with the
parameter, holomorphic inside with derivative `den c`, injective on the closed disc. -/

noncomputable section
open Set Filter Topology Complex MeasureTheory
open scoped ComplexConjugate
namespace CriticalFK.P30

def scF (c z : ℂ) : ℂ := ∫ t in (0 : ℝ)..1, z * den c ((t : ℂ) * z)

theorem measurable_isq : Measurable isq := measurable_id.pow_const _

theorem measurable_den (c : ℂ) : Measurable (den c) := by
  unfold den
  exact (measurable_isq.comp (by fun_prop)).mul (measurable_isq.comp (by fun_prop))

theorem intervalIntegrable_bound (m : ℝ) (hm : 0 < m) :
    IntervalIntegrable (fun t : ℝ => (m * (1 - t)) ^ (-(1 / 2) : ℝ)) volume 0 1 := by
  have h1 : IntervalIntegrable (fun t : ℝ => t ^ (-(1 / 2) : ℝ)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have h2 := (h1.comp_sub_left 1).symm.const_mul (m ^ (-(1 / 2) : ℝ))
  simp only [sub_self, sub_zero] at h2
  refine h2.congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
  rw [uIoc_of_le zero_le_one] at ht
  rw [Real.mul_rpow hm.le (by linarith [ht.2])]

theorem norm_smul_lt {z : ℂ} (hz : ‖z‖ ≤ 1) {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    ‖(t : ℂ) * z‖ ≤ t ∧ ‖(t : ℂ) * z‖ < 1 := by
  have : ‖(t : ℂ) * z‖ ≤ t := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg h0]; nlinarith [norm_nonneg z]
  exact ⟨this, this.trans_lt h1⟩

theorem ae_ne_one : ∀ᵐ t : ℝ, t ≠ 1 := by simp [ae_iff]

/-- The parameters: `c` on the circle, not real; `z` in the closed disc. -/
def params : Set (ℂ × ℂ) := {p | ‖p.1‖ = 1 ∧ ‖p.2‖ ≤ 1}

theorem integrable_scF {c z : ℂ} (hc : ‖c‖ = 1) (hc' : c ≠ conj c) (hz : ‖z‖ ≤ 1) :
    IntervalIntegrable (fun t : ℝ => z * den c ((t : ℂ) * z)) volume 0 1 := by
  have hm : 0 < ‖c - conj c‖ / 2 := by have := norm_pos_iff.2 (sub_ne_zero.2 hc'); positivity
  refine (intervalIntegrable_bound _ hm).mono_fun
    ((measurable_const.mul ((measurable_den c).comp (by fun_prop))).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_restrict_of_ae ae_ne_one] with t ht h1
  rw [uIoc_of_le zero_le_one] at ht
  have h2 := lt_of_le_of_ne ht.2 h1
  have h3 := den_bound hc h2 (norm_smul_lt hz ht.1.le h2).1 hm le_rfl
  rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (mul_nonneg hm.le (by linarith)) _)]
  calc _ ≤ 1 * ‖den c ((t : ℂ) * z)‖ := by gcongr
    _ ≤ _ := by rw [one_mul]; exact h3

theorem continuousWithinAt_scF {c z : ℂ} (hc : ‖c‖ = 1) (hc' : c ≠ conj c) (hz : ‖z‖ ≤ 1) :
    ContinuousWithinAt (fun p : ℂ × ℂ => scF p.1 p.2) params (c, z) := by
  have hm : 0 < ‖c - conj c‖ / 4 := by have := norm_pos_iff.2 (sub_ne_zero.2 hc'); positivity
  have hev : ∀ᶠ p : ℂ × ℂ in 𝓝[params] (c, z),
      ‖c - conj c‖ / 4 ≤ ‖p.1 - conj p.1‖ / 2 ∧ ‖p.1‖ = 1 ∧ ‖p.2‖ ≤ 1 := by
    have hct : Continuous fun p : ℂ × ℂ => ‖p.1 - conj p.1‖ / 2 :=
      ((continuous_fst.sub (continuous_conj.comp continuous_fst)).norm).div_const 2
    have h1 : ∀ᶠ p : ℂ × ℂ in 𝓝 (c, z), ‖c - conj c‖ / 4 < ‖p.1 - conj p.1‖ / 2 :=
      hct.continuousAt.eventually_const_lt (by simp only; linarith)
    filter_upwards [h1.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with p h2 h3
    exact ⟨h2.le, h3⟩
  refine intervalIntegral.continuousWithinAt_of_dominated_interval
    (F := fun (p : ℂ × ℂ) (t : ℝ) => p.2 * den p.1 ((t : ℂ) * p.2))
    (bound := fun t => (‖c - conj c‖ / 4 * (1 - t)) ^ (-(1 / 2) : ℝ)) ?_ ?_
    (intervalIntegrable_bound _ hm) ?_
  · exact Eventually.of_forall fun p =>
      (measurable_const.mul ((measurable_den p.1).comp (by fun_prop))).aestronglyMeasurable
  · filter_upwards [hev] with p hp
    filter_upwards [ae_ne_one] with t h1 ht
    rw [uIoc_of_le zero_le_one] at ht
    have h2 := lt_of_le_of_ne ht.2 h1
    have h3 := den_bound hp.2.1 h2 (norm_smul_lt hp.2.2 ht.1.le h2).1 hm hp.1
    rw [norm_mul]
    calc _ ≤ 1 * ‖den p.1 ((t : ℂ) * p.2)‖ := by gcongr; exact hp.2.2
      _ ≤ _ := by rw [one_mul]; exact h3
  · filter_upwards [ae_ne_one] with t h1 ht
    rw [uIoc_of_le zero_le_one] at ht
    have h2 := (norm_smul_lt hz ht.1.le (lt_of_le_of_ne ht.2 h1)).2
    have h3 := continuousAt_den hc h2.le (ne_one_of_norm_lt hc h2)
      (ne_one_of_norm_lt (by simpa using hc) h2)
    have h4 : ContinuousAt (fun p : ℂ × ℂ => (p.1, (t : ℂ) * p.2)) (c, z) := by fun_prop
    have h5 : ContinuousAt ((fun p : ℂ × ℂ => den p.1 p.2) ∘
        fun p : ℂ × ℂ => (p.1, (t : ℂ) * p.2)) (c, z) := ContinuousAt.comp h3 h4
    have h6 : ContinuousAt (fun p : ℂ × ℂ => den p.1 ((t : ℂ) * p.2)) (c, z) := h5
    have h7 : ContinuousAt (fun p : ℂ × ℂ => p.2) (c, z) := continuousAt_snd
    exact (h7.mul h6).continuousWithinAt

theorem continuousOn_scF {c : ℂ} (hc : ‖c‖ = 1) (hc' : c ≠ conj c) :
    ContinuousOn (scF c) (Metric.closedBall 0 1) := by
  intro z hz
  have hz' : ‖z‖ ≤ 1 := by simpa using hz
  exact (continuousWithinAt_scF hc hc' hz').comp (f := fun z => (c, z))
    (t := params) (by fun_prop : Continuous fun z : ℂ => (c, z)).continuousWithinAt
    fun w hw => ⟨hc, by simpa using hw⟩

theorem hasDerivAt_scF {c z : ℂ} (hc : ‖c‖ = 1) (hz : ‖z‖ < 1) :
    HasDerivAt (scF c) (den c z) z := by
  obtain ⟨G, hG⟩ := (differentiableOn_den hc).isExactOn_ball
  have key : ∀ w ∈ Metric.ball (0 : ℂ) 1, scF c w = G w - G 0 := by
    intro w hw
    have hw' : ‖w‖ < 1 := by simpa using hw
    have hmem : ∀ t ∈ uIcc (0 : ℝ) 1, (t : ℂ) * w ∈ Metric.ball (0 : ℂ) 1 := by
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg ht.1]
      nlinarith [norm_nonneg w, ht.2]
    have h1 : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => G ((t : ℂ) * w))
        (w * den c ((t : ℂ) * w)) t := by
      intro t ht
      have h2 : HasDerivAt (fun t : ℝ => (t : ℂ) * w) w t := by
        simpa using (hasDerivAt_id t).ofReal_comp.mul_const w
      have := (hG _ (hmem t ht)).comp t h2
      rwa [mul_comm] at this
    have hc1 : ContinuousOn (fun t : ℝ => w * den c ((t : ℂ) * w)) (uIcc 0 1) :=
      continuousOn_const.mul ((differentiableOn_den hc).continuousOn.comp (by fun_prop) hmem)
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt h1 hc1.intervalIntegrable
    simpa [scF] using this
  have hz' : z ∈ Metric.ball (0 : ℂ) 1 := by simpa using hz
  refine ((hG z hz').sub_const (G 0)).congr_of_eventuallyEq ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds hz'] with w hw using key w hw

theorem injOn_scF {c : ℂ} (hc : ‖c‖ = 1) (hc' : c ≠ conj c) :
    InjOn (scF c) (Metric.closedBall 0 1) := by
  intro z hz w hw e
  by_contra hne
  have hz' : ‖z‖ ≤ 1 := by simpa using hz
  have hw' : ‖w‖ ≤ 1 := by simpa using hw
  let γ : ℝ → ℂ := fun t => w + (t : ℂ) * (z - w)
  have hγc : Continuous γ := by fun_prop
  have hγe : ∀ t : ℝ, (1 - t) • w + t • z = γ t := by
    intro t
    show (1 - t) • w + t • z = w + (t : ℂ) * (z - w)
    rw [real_smul, real_smul]; push_cast; ring
  have hin : ∀ t ∈ Ioo (0 : ℝ) 1, ‖γ t‖ < 1 := by
    intro t ht
    have h := (strictConvex_closedBall ℝ (0 : ℂ) 1) hw hz (Ne.symm hne)
      (sub_pos.2 ht.2) ht.1 (by ring)
    rwa [interior_closedBall _ one_ne_zero, mem_ball_zero_iff, hγe] at h
  have hcl : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Metric.closedBall (0 : ℂ) 1 := by
    intro t ht
    have h := (convex_closedBall (0 : ℂ) 1) hw hz (sub_nonneg.2 ht.2) ht.1 (by ring)
    rwa [hγe] at h
  let h : ℝ → ℝ := fun t => (scF c (γ t) * conj (z - w)).re
  have hcont : ContinuousOn h (Icc 0 1) :=
    continuous_re.comp_continuousOn (((continuousOn_scF hc hc').comp hγc.continuousOn hcl).mul
      continuousOn_const)
  have hmono : StrictMonoOn h (Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) hcont fun t ht => ?_
    rw [interior_Icc] at ht
    have h1 : HasDerivAt γ (z - w) t := by
      simpa [γ] using ((hasDerivAt_id t).ofReal_comp.mul_const (z - w)).const_add w
    have h2 := ((hasDerivAt_scF hc (hin t ht)).comp t h1).mul_const (conj (z - w))
    have h3 : HasDerivAt h ((den c (γ t) * (z - w) * conj (z - w)).re) t :=
      reCLM.hasFDerivAt.comp_hasDerivAt t h2
    rw [h3.deriv, mul_assoc, mul_conj, re_mul_ofReal]
    have h4 := den_re_pos hc (hin t ht).le (ne_one_of_norm_lt hc (hin t ht))
      (ne_one_of_norm_lt (by simpa using hc) (hin t ht))
    exact mul_pos h4 (normSq_pos.2 (sub_ne_zero.2 hne))
  have h01 := hmono (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) one_pos
  simp only [h, γ, ofReal_zero, zero_mul, add_zero, ofReal_one, one_mul, add_sub_cancel, e] at h01
  exact lt_irrefl _ h01

theorem scF_neg (c z : ℂ) : scF c (-z) = -scF c z := by
  simp only [scF, mul_neg, den_neg, neg_mul]
  exact intervalIntegral.integral_neg

theorem scF_conj {c z : ℂ} (hc : ‖c‖ = 1) (hz : ‖z‖ ≤ 1) : scF c (conj z) = conj (scF c z) := by
  simp only [scF]
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    ← integral_conj]
  refine setIntegral_congr_ae measurableSet_Ioc ?_
  filter_upwards [ae_ne_one] with t h1 ht
  have h2 := (norm_smul_lt hz ht.1.le (lt_of_le_of_ne ht.2 h1)).2
  rw [map_mul, ← den_conj hc h2]
  simp

end CriticalFK.P30
