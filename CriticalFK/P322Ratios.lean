import CriticalFK.S14StatementsUnits
import CriticalFK.P70Units

/-! P322: the analytic clause of L7.21 (p. 128): ratios of the peeling clocks and of
asymptotic inverses of `B`. No hypotheses. -/
noncomputable section
open Filter
open scoped Topology
namespace CriticalFK.P322

/-- If the ratio of two scales has a positive limit, their logarithms are asymptotic. -/
theorem log_ratio {P P' : ℕ → ℝ} {r : ℝ} (hr : 0 < r) (hP : Tendsto P atTop atTop)
    (h : Tendsto (fun n => P' n / P n) atTop (𝓝 r)) :
    Tendsto (fun n => Real.log (P' n) / Real.log (P n)) atTop (𝓝 1) := by
  have hl : Tendsto (fun n => Real.log (P n)) atTop atTop := Real.tendsto_log_atTop.comp hP
  have h1 : Tendsto (fun n => Real.log (P' n / P n) / Real.log (P n) + 1) atTop (𝓝 (0 + 1)) :=
    (((Real.continuousAt_log hr.ne').tendsto.comp h).div_atTop hl).add_const 1
  rw [zero_add] at h1
  refine h1.congr' ?_
  filter_upwards [hP.eventually_gt_atTop 0, hl.eventually_gt_atTop 0, h.eventually_const_lt hr]
    with n h0 hl0 hq
  have hP' : P' n ≠ 0 := by rintro hz; simp [hz] at hq
  rw [Real.log_div hP' h0.ne']
  field_simp
  ring

theorem peeling_ratio {P P' : ℕ → ℝ} {r : ℝ} (hr : 0 < r) (hP : Tendsto P atTop atTop)
    (h : Tendsto (fun n => P' n / P n) atTop (𝓝 r)) :
    Tendsto (fun n => F05.peelingTime (P' n) / F05.peelingTime (P n)) atTop (𝓝 r) := by
  have h1 := h.div (log_ratio hr hP h) one_ne_zero
  rw [div_one] at h1
  refine h1.congr fun n => ?_
  have hpi : Real.pi ^ 2 / 2 ≠ 0 := by positivity
  simp only [F05.peelingTime, Pi.div_apply]
  rw [mul_div_assoc (Real.pi ^ 2 / 2) (P' n), mul_div_assoc (Real.pi ^ 2 / 2) (P n),
    mul_div_mul_left _ _ hpi, div_div_div_comm]

/-- `log (B n)` is asymptotic to `(log n) / 2`. -/
theorem log_B : Tendsto (fun n : ℕ => Real.log (S03.B n) / Real.log n) atTop (𝓝 (1 / 2)) := by
  have hl : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun n : ℕ => Real.log (2 / Real.pi) / Real.log (n : ℝ) + 1 / 2 +
      Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) atTop (𝓝 (0 + 1 / 2 + 0)) :=
    ((tendsto_const_nhds.div_atTop hl).add_const _).add
      (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hl)
  rw [zero_add, add_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1, hl.eventually_gt_atTop 0] with n hn hl0
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : Real.sqrt n ≠ 0 := (Real.sqrt_pos.2 hn0).ne'
  have hc : 2 / Real.pi ≠ 0 := by positivity
  rw [S03.B, Real.log_mul (mul_ne_zero hc hs) hl0.ne', Real.log_mul hc hs, Real.log_sqrt hn0.le]
  field_simp

theorem inverse_ratio {P P' : ℕ → ℝ} {r : ℝ} (hr : 0 < r) (hP : Tendsto P atTop atTop)
    (h : Tendsto (fun n => P' n / P n) atTop (𝓝 r)) {v v' : ℕ → ℕ}
    (hv : Tendsto v atTop atTop) (hv' : Tendsto v' atTop atTop)
    (h1 : Tendsto (fun n => S03.B (v n) / P n) atTop (𝓝 1))
    (h2 : Tendsto (fun n => S03.B (v' n) / P' n) atTop (𝓝 1)) :
    Tendsto (fun n => (v' n : ℝ) / v n) atTop (𝓝 (r ^ 2)) := by
  have hB : Tendsto (fun n => S03.B (v' n) / S03.B (v n)) atTop (𝓝 r) := by
    have h3 := (h2.mul h).div h1 one_ne_zero
    rw [one_mul, div_one] at h3
    refine h3.congr' ?_
    filter_upwards [hP.eventually_gt_atTop 0, h.eventually_const_lt hr] with n h0 hq
    have hP' : P' n ≠ 0 := by rintro hz; simp [hz] at hq
    have := h0.ne'
    simp only [Pi.div_apply]
    rw [div_mul_div_cancel₀ hP', div_div_div_cancel_right₀ this]
  have hlB := log_ratio hr (P70.B_tendsto.comp hv) hB
  have hl : Tendsto (fun n => Real.log (v n : ℝ) / Real.log (v' n : ℝ)) atTop (𝓝 1) := by
    have h3 := ((log_B.comp hv').div (log_B.comp hv) (by norm_num)).div hlB one_ne_zero
    rw [div_self (by norm_num : (1 / 2 : ℝ) ≠ 0), div_one] at h3
    refine h3.congr' ?_
    filter_upwards [(Real.tendsto_log_atTop.comp (P70.B_tendsto.comp hv)).eventually_gt_atTop 0,
      (Real.tendsto_log_atTop.comp (P70.B_tendsto.comp hv')).eventually_gt_atTop 0,
      hv.eventually_ge_atTop 2, hv'.eventually_ge_atTop 2] with n ha hb hn hn'
    have hc : 0 < Real.log (v n : ℝ) := Real.log_pos (by exact_mod_cast hn)
    have hd : 0 < Real.log (v' n : ℝ) := Real.log_pos (by exact_mod_cast hn')
    simp only [Function.comp_apply, Pi.div_apply] at ha hb ⊢
    field_simp
  have h4 := (hB.mul hl).pow 2
  rw [mul_one] at h4
  refine h4.congr' ?_
  filter_upwards [hv.eventually_ge_atTop 2, hv'.eventually_ge_atTop 2] with n hn hn'
  have hc : 0 < Real.log (v n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hd : 0 < Real.log (v' n : ℝ) := Real.log_pos (by exact_mod_cast hn')
  have ha : (0 : ℝ) < v n := by exact_mod_cast (show 0 < v n by omega)
  have hb : (0 : ℝ) < v' n := by exact_mod_cast (show 0 < v' n by omega)
  have hsa := Real.sqrt_pos.2 ha
  have hsb := Real.sqrt_pos.2 hb
  have e : S03.B (v' n) / S03.B (v n) * (Real.log (v n : ℝ) / Real.log (v' n : ℝ)) =
      Real.sqrt (v' n) / Real.sqrt (v n) := by
    simp only [S03.B]
    field_simp
  rw [e, div_pow, Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]

theorem FixedUnitRatios_of : CriticalFK.S14.FixedUnitRatios :=
  fun _ _ _ hr hP h => ⟨peeling_ratio hr hP h,
    fun _ _ hv hv' h1 h2 => inverse_ratio hr hP h hv hv' h1 h2⟩

end CriticalFK.P322
