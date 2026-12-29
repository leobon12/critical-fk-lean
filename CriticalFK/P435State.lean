import CriticalFK.P435Conv
import CriticalFK.P435Test
import CriticalFK.P282Chart
import CriticalFK.P91Labels
import CriticalFK.P98WeakBorel

/-! P435, second cut, part 17: smoothed tests, whose readings by area are integrals of continuous functions of the state of the bead. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal Classical BoundedContinuousFunction

namespace CriticalFK.P435

/-! ## The profile -/

/-- `(e^y + e^{-y})^{-2}`. -/
def rh (y : ℝ) : ℝ := ((Real.exp y + Real.exp (-y)) ^ 2)⁻¹

theorem rh_nonneg (y : ℝ) : 0 ≤ rh y := by unfold rh; positivity
theorem rh_pos (y : ℝ) : 0 < rh y := by unfold rh; positivity
theorem rh_cont : Continuous rh := by
  unfold rh
  exact Continuous.inv₀ (by fun_prop) fun y => by positivity
theorem rh_le (y : ℝ) : rh y ≤ Real.exp (-2 * |y|) := by
  have h : ∀ z : ℝ, Real.exp (2 * z) ≤ (Real.exp z + Real.exp (-z)) ^ 2 := fun z => by
    have e : Real.exp (2 * z) = Real.exp z ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [e]; exact pow_le_pow_left₀ (Real.exp_pos _).le (le_add_of_nonneg_right (Real.exp_pos _).le) 2
  have h2 : Real.exp (2 * |y|) ≤ (Real.exp y + Real.exp (-y)) ^ 2 := by
    rcases abs_cases y with ⟨e, -⟩ | ⟨e, -⟩
    · rw [e]; exact h y
    · rw [e]; have := h (-y); rwa [neg_neg, add_comm (Real.exp (-y))] at this
  unfold rh
  have e : Real.exp (-2 * |y|) = (Real.exp (2 * |y|))⁻¹ := by rw [← Real.exp_neg]; congr 1; ring
  rw [e]
  exact inv_anti₀ (Real.exp_pos _) h2

/-- The mass of the profile. -/
def Nr : ℝ≥0∞ := ∫⁻ y, ENNReal.ofReal (rh y)

theorem Nr_le : Nr ≤ 1 := by
  have h1 : ∫ x : ℝ, Real.exp (-2 * |x|) = 1 := by
    rw [integral_comp_abs (f := fun x => Real.exp (-2 * x)), integral_exp_mul_Ioi (by norm_num) 0]; norm_num
  have h2 : Integrable fun x : ℝ => Real.exp (-2 * |x|) := by
    by_contra h; rw [integral_undef h] at h1; norm_num at h1
  unfold Nr
  calc _ ≤ ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-2 * |x|)) := lintegral_mono fun y => ENNReal.ofReal_le_ofReal (rh_le y)
    _ = 1 := by rw [← ofReal_integral_eq_lintegral_ofReal h2 (ae_of_all _ fun x => (Real.exp_pos _).le), h1, ENNReal.ofReal_one]

theorem Nr_ne : Nr ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top Nr_le
theorem measurable_rh : Measurable fun y => ENNReal.ofReal (rh y) := rh_cont.measurable.ennreal_ofReal
theorem Nr_pos : Nr ≠ 0 := by
  unfold Nr
  rw [Ne, lintegral_eq_zero_iff measurable_rh]
  intro h
  obtain ⟨y, hy⟩ := h.exists
  exact (ENNReal.ofReal_pos.2 (rh_pos y)).ne' hy

/-! ## Smoothed tests -/

theorem meas_dle (g : HField) : Measurable fun y : ℝ => dl (Real.exp y) g :=
  Measurable.comp (g := fun q : HField × ℝ => chg 2 hWin (mulChart (Real.exp q.2 : ℝ)) q.1) (f := fun y : ℝ => (g, y))
    (S13K.measurable_dil 2) measurable_prodMk_left

theorem meas_dle₂ : Measurable fun q : ℝ × HField => dl (Real.exp q.1) q.2 :=
  Measurable.comp (g := fun q : HField × ℝ => chg 2 hWin (mulChart (Real.exp q.2 : ℝ)) q.1) (f := fun q : ℝ × HField => (q.2, q.1))
    (S13K.measurable_dil 2) measurable_swap

theorem meas_test {Θ : HField → ℝ≥0∞} (hΘ : Measurable Θ) (m : ℕ) (g : HField) : Measurable fun y : ℝ => Θ (dl (Real.exp (y / (m + 1))) g) := by
  have h : Measurable fun y : ℝ => dl (Real.exp (y / (m + 1))) g :=
    Measurable.comp (g := fun y : ℝ => dl (Real.exp y) g) (f := fun y : ℝ => y / (m + 1)) (meas_dle g) (measurable_id.div_const _)
  exact hΘ.comp h

theorem meas_test₂ {Θ : HField → ℝ≥0∞} (hΘ : Measurable Θ) (m : ℕ) : Measurable fun q : HField × ℝ => Θ (dl (Real.exp (q.2 / (m + 1))) q.1) := by
  have h : Measurable fun q : HField × ℝ => dl (Real.exp (q.2 / (m + 1))) q.1 :=
    Measurable.comp (g := fun q : ℝ × HField => dl (Real.exp q.1) q.2) (f := fun q : HField × ℝ => (q.2 / (m + 1), q.1)) meas_dle₂
      ((measurable_snd.div_const _).prodMk measurable_fst)
  exact hΘ.comp h

/-- The test `Θ`, averaged over dilations on the scale `1/(m+1)`. -/
def sm (m : ℕ) (Θ : HField → ℝ≥0∞) (g : HField) : ℝ≥0∞ := ∫⁻ y, ENNReal.ofReal (rh y) * Θ (dl (Real.exp (y / (m + 1))) g)

theorem ct_sm (m : ℕ) {Θ : HField → ℝ≥0∞} (T : Ct Θ) : Ct (sm m Θ) := by
  have m1 := meas_test T.meas m
  refine ⟨?_, fun g => ?_, fun g g₀ h => ?_⟩
  · have : Measurable fun q : HField × ℝ => ENNReal.ofReal (rh q.2) * Θ (dl (Real.exp (q.2 / (m + 1))) q.1) :=
      (measurable_rh.comp measurable_snd).mul (meas_test₂ T.meas m)
    exact this.lintegral_prod_right'
  · refine le_trans (lintegral_mono fun y => ?_) Nr_le
    exact mul_le_of_le_one_right' (T.le _)
  · refine tendsto_lintegral_of_dominated_convergence (fun y => ENNReal.ofReal (rh y)) (fun n => measurable_rh.mul (m1 _))
      (fun n => ae_of_all _ fun y => mul_le_of_le_one_right' (T.le _)) Nr_ne (ae_of_all _ fun y => ?_)
    refine ENNReal.Tendsto.const_mul (T.lim _ _ fun φ => ?_) (Or.inr ENNReal.ofReal_ne_top)
    exact P290.chg_tendsto (γ := fun _ => 2) (γ₀ := 2) tendsto_const_nhds (fun _ => conf_mul_half (Real.exp_pos _)) (conf_mul_half (Real.exp_pos _))
      (tlu_mul tendsto_const_nhds) h φ

/-- The smoothed tests converge. -/
theorem sm_lim {Θ : HField → ℝ≥0∞} (T : Ct Θ) (g : HField) : Tendsto (fun m => sm m Θ g) atTop (𝓝 (Nr * Θ g)) := by
  have e : Nr * Θ g = ∫⁻ y, ENNReal.ofReal (rh y) * Θ (dl 1 g) := by
    rw [lintegral_mul_const _ measurable_rh, dl_one]; rfl
  rw [e]
  refine tendsto_lintegral_of_dominated_convergence (fun y => ENNReal.ofReal (rh y))
    (fun n => measurable_rh.mul (meas_test T.meas n g))
    (fun n => ae_of_all _ fun y => mul_le_of_le_one_right' (T.le _)) Nr_ne (ae_of_all _ fun y => ?_)
  refine ENNReal.Tendsto.const_mul ?_ (Or.inr ENNReal.ofReal_ne_top)
  have h1 : Tendsto (fun m : ℕ => Real.exp (y / ((m : ℝ) + 1))) atTop (𝓝 1) := by
    have h2 : Tendsto (fun m : ℕ => y / ((m : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have := (Real.continuous_exp.tendsto 0).comp h2
    rw [Real.exp_zero] at this; exact this
  have h3 := T.chart (f := fun m : ℕ => mulChart ((Real.exp (y / ((m : ℝ) + 1)) : ℝ) : ℂ)) (F := mulChart ((1 : ℝ) : ℂ))
    (fun m => conf_mul_half (Real.exp_pos _)) (conf_mul_half one_pos) (tlu_mul h1) g
  exact h3

/-! ## The kernel -/

/-- The kernel of the smoothed reading, on the half-plane. -/
def ker (m : ℕ) (y r : ℝ) : ℝ := (m + 1) * rh ((m + 1) * (y - Real.log r))

/-- The kernel on the disk: `r² = ‖1+u‖²/‖1-u‖²`. -/
def kd (m : ℕ) (y : ℝ) (u : ℂ) : ℝ :=
  let a := Real.exp (2 * ((m + 1) * y))
  let p := (‖1 + u‖ ^ 2) ^ (m + 1)
  let q := (‖1 - u‖ ^ 2) ^ (m + 1)
  (m + 1) * (a * p * q / (a * q + p) ^ 2)

theorem kd_den (m : ℕ) (y : ℝ) (u : ℂ) : 0 < Real.exp (2 * ((m + 1) * y)) * (‖1 - u‖ ^ 2) ^ (m + 1) + (‖1 + u‖ ^ 2) ^ (m + 1) := by
  by_cases h : ‖1 + u‖ = 0
  · have h1 : u = -1 := by rw [norm_eq_zero] at h; linear_combination h
    have : 0 < ‖(1 : ℂ) - u‖ := by rw [h1]; norm_num
    positivity
  · have : 0 < ‖1 + u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h)
    positivity

theorem kd_cont (m : ℕ) (y : ℝ) : Continuous (kd m y) := by
  unfold kd
  exact continuous_const.mul (Continuous.div (by fun_prop) (by fun_prop) fun u => (pow_pos (kd_den m y u) 2).ne')

theorem kd_nonneg (m : ℕ) (y : ℝ) (u : ℂ) : 0 ≤ kd m y u := by unfold kd; positivity

theorem kd_le (m : ℕ) (y : ℝ) (u : ℂ) : kd m y u ≤ m + 1 := by
  have h := kd_den m y u
  unfold kd
  refine mul_le_of_le_one_right (by positivity) ?_
  rw [div_le_one (pow_pos h 2)]
  have h1 : 0 ≤ Real.exp (2 * ((m + 1) * y)) * (‖1 - u‖ ^ 2) ^ (m + 1) := by positivity
  have h2 : 0 ≤ (‖1 + u‖ ^ 2) ^ (m + 1) := by positivity
  nlinarith [mul_nonneg h1 h2, sq_nonneg (Real.exp (2 * ((m + 1) * y)) * (‖1 - u‖ ^ 2) ^ (m + 1)), sq_nonneg ((‖1 + u‖ ^ 2) ^ (m + 1))]

theorem kd_cayley (m : ℕ) (y : ℝ) {w : ℂ} (hw : w ∈ H) : kd m y (S04.cayley w) = ker m y ‖w‖ := by
  have hn : 0 < ‖w‖ := norm_pos_of hw
  have hw' : 0 < w.im := hw
  have h0 : w + Complex.I ≠ 0 := QuantumZipper.CA.add_I_ne_zero_of_im_nonneg hw'.le
  have hd : 0 < ‖w + Complex.I‖ := norm_pos_iff.2 h0
  have e1 : ‖1 + S04.cayley w‖ = 2 * ‖w‖ / ‖w + Complex.I‖ := by
    have : 1 + S04.cayley w = 2 * w / (w + Complex.I) := by unfold S04.cayley; field_simp; ring
    rw [this, norm_div, norm_mul]; norm_num
  have e2 : ‖1 - S04.cayley w‖ = 2 / ‖w + Complex.I‖ := by
    have : 1 - S04.cayley w = 2 * Complex.I / (w + Complex.I) := by unfold S04.cayley; field_simp; ring
    rw [this, norm_div, norm_mul, Complex.norm_I]; norm_num
  set d := ‖w + Complex.I‖
  set r := ‖w‖
  set A := Real.exp ((m + 1) * y) with hA
  set R := r ^ (m + 1) with hR
  have hR0 : 0 < R := pow_pos hn _
  have hA0 : 0 < A := Real.exp_pos _
  have e3 : Real.exp (2 * ((m + 1) * y)) = A ^ 2 := by rw [hA, ← Real.exp_nat_mul]; norm_num
  have e4 : Real.exp ((m + 1) * (y - Real.log r)) = A / R := by
    rw [mul_sub, Real.exp_sub, hR]
    congr 1
    have : (((m + 1 : ℕ) : ℝ)) * Real.log r = (m + 1) * Real.log r := by push_cast; ring
    rw [← this, Real.exp_nat_mul, Real.exp_log hn]
  have e5 : Real.exp (-((m + 1) * (y - Real.log r))) = R / A := by rw [Real.exp_neg, e4, inv_div]
  unfold kd ker rh
  simp only []
  rw [e1, e2, e3, e4, e5]
  set c := ((2 / d) ^ 2) ^ (m + 1) with hc
  have hc0 : 0 < c := by positivity
  have e6 : ((2 * r / d) ^ 2) ^ (m + 1) = c * R ^ 2 := by
    rw [hc, hR, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm (m + 1) 2, ← mul_pow]; ring
  rw [e6]
  congr 1
  have h1 : A ^ 2 * c + c * R ^ 2 ≠ 0 := by positivity
  have h2 : A / R + R / A ≠ 0 := by positivity
  field_simp

end CriticalFK.P435
