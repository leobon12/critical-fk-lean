import CriticalFK.F14ActivityEndpoints
import CriticalFK.F03EllipticPositiveLog

namespace CriticalFK.F14
open Real Set Filter
open scoped Topology

lemma Jminus_tendsto_atTop : Tendsto F03.Jminus (𝓝[>] 0) atTop := by
  have hr : Tendsto (fun r : ℝ => F03.Jminus r / log (1 / r)) (𝓝[>] 0)
      (𝓝 (1 / π)) := by
    have h := Complex.continuous_re.continuousAt.tendsto.comp
      F03.complexJminus_positive_log_limit
    have he : (fun r : ℝ => (F03.complexJminus (r : ℂ) / (log (1 / r) : ℂ)).re) =ᶠ[𝓝[>] 0]
        (fun r => F03.Jminus r / log (1 / r)) := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      rw [F03.complexJminus_ofReal hr.le, ← Complex.ofReal_div, Complex.ofReal_re]
    simpa using h.congr' he
  have hl : Tendsto (fun r : ℝ => log (1 / r)) (𝓝[>] 0) atTop := by
    simpa only [one_div, log_inv, Function.comp_def] using
      tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have h := hr.pos_mul_atTop (by positivity : 0 < 1 / π) hl
  apply h.congr'
  filter_upwards [hl.eventually (eventually_gt_atTop (0 : ℝ))] with r hr
  exact div_mul_cancel₀ _ hr.ne'

lemma activity_cut_limits {q : ℕ → ℝ} (hq : ∀ n, F03.cStar < q n)
    (hl : Tendsto q atTop (𝓝 F03.cStar)) :
    Tendsto (fun n => q n / F03.moment (activityA (q n)) (activityB (q n)) (-1))
      atTop (𝓝 0) ∧
    Tendsto (fun n => F03.moment (activityA (q n)) (activityB (q n)) 2)
      atTop (𝓝 (π ^ 2)) := by
  have hc0 : 0 < F03.cStar := by unfold F03.cStar; positivity
  have hc2 : F03.cStar ^ 2 = 8 := sq_sqrt (by norm_num)
  have hA n := (activity_endpoints (hq n)).1
  have hAB n := (activity_endpoints (hq n)).2.1
  obtain ⟨ha, hb, _⟩ := F03.critical_cut_limit hA hAB (fun n => hc0.trans (hq n))
    (fun n => (activity_endpoints (hq n)).2.2.1)
    (fun n => (activity_endpoints (hq n)).2.2.2) hl
  have ha' : Tendsto (fun n => activityA (q n)) atTop (𝓝 0) := by
    simpa only [sq_sqrt (hA _).le, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using ha.pow 2
  have hb' : Tendsto (fun n => activityB (q n)) atTop (𝓝 ((π * F03.cStar / 2) ^ 2)) := by
    simpa only [sq_sqrt ((hA _).trans (hAB _)).le] using hb.pow 2
  have hsig : Tendsto (fun n => activityA (q n) / activityB (q n)) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, Eventually.of_forall fun n => div_pos (hA n) ((hA n).trans (hAB n))⟩
    have hh := ha'.div hb' (by positivity : (π * F03.cStar / 2) ^ 2 ≠ 0)
    simp only [zero_div] at hh
    exact hh
  constructor
  · have hj := Jminus_tendsto_atTop.comp hsig
    have hh := (hl.mul hb).div_atTop hj
    apply hh.congr'
    exact Eventually.of_forall fun n => by
      dsimp only [Function.comp_def]
      rw [(F03.scaled_moments (hA n) (hAB n)).2, div_div_eq_mul_div]
  · have hh := (ha'.add hb').div_const 2
    have he : (0 + (π * F03.cStar / 2) ^ 2) / 2 = π ^ 2 := by
      rw [div_pow, mul_pow, hc2]
      ring
    rw [he] at hh
    exact hh.congr' (Eventually.of_forall fun n =>
      (F03.moment_two (hA n).le (hAB n).le).symm)

lemma activityMoment_derivative_limit {q : ℕ → ℝ} (hq : ∀ n, F03.cStar < q n)
    (hl : Tendsto q atTop (𝓝 F03.cStar)) :
    Tendsto (fun n => 1 + (q n / F03.moment (activityA (q n)) (activityB (q n)) (-1) -
      F03.moment (activityA (q n)) (activityB (q n)) 2) / 4)
      atTop (𝓝 (1 - π ^ 2 / 4)) := by
  obtain ⟨hi, hm⟩ := activity_cut_limits hq hl
  have hh := ((hi.sub hm).div_const 4).const_add 1
  simpa only [Pi.sub_apply, zero_sub, neg_div, add_neg_cancel_left, ← sub_eq_add_neg] using hh

end CriticalFK.F14
