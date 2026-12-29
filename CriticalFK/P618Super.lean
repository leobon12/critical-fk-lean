import CriticalFK.P618Exit
import Mathlib.MeasureTheory.Integral.Layercake

/-! P618: real inequalities for the exit law, which give supersolutions for the walk of the logarithmic conformal radius. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace CriticalFK.P618

/-- The exponent. -/
def bb : ℝ := 1 / 64
theorem bb_pos : 0 < bb := by unfold bb; norm_num

/-- Weight of a cell. -/
def wt (t : ℝ) : ℝ := if 0 ≤ t then Real.exp (-bb * t) else 0

/-- Bounded increasing function. -/
def vv (y : ℝ) : ℝ := Real.exp bb - min (Real.exp (-bb * y)) (Real.exp bb)

theorem wt_nonneg (t : ℝ) : 0 ≤ wt t := by unfold wt; split_ifs <;> positivity
theorem wt_le (t : ℝ) : wt t ≤ Real.exp (-bb * t) := by unfold wt; split_ifs; exacts [le_rfl, (Real.exp_pos _).le]
theorem wt_le_one (t : ℝ) : wt t ≤ 1 := by
  unfold wt; split_ifs with h
  · exact Real.exp_le_one_iff.2 (by have := mul_nonneg bb_pos.le h; linarith)
  · exact zero_le_one
theorem vv_nonneg (y : ℝ) : 0 ≤ vv y := sub_nonneg.2 (min_le_right _ _)
theorem vv_le (y : ℝ) : vv y ≤ Real.exp bb := sub_le_self _ (le_min (Real.exp_pos _).le (Real.exp_pos _).le)
theorem vv_mono : Monotone vv := fun a b hab => by
  refine sub_le_sub_left (min_le_min_right _ (Real.exp_le_exp.2 ?_)) _
  have := mul_le_mul_of_nonneg_left hab bb_pos.le
  linarith
theorem measurable_wt : Measurable wt := by
  unfold wt
  exact Measurable.ite measurableSet_Ici (by fun_prop) measurable_const
theorem measurable_vv : Measurable vv := vv_mono.measurable

variable {τ : Measure ℝ}

/-- Exponential moment. -/
def phi (τ : Measure ℝ) : ℝ := ∫ x, Real.exp (bb * x) ∂τ
/-- Gain. -/
def gain (τ : Measure ℝ) : ℝ := ∫ x, (min (Real.exp (bb * x)) (Real.exp bb) - 1) ∂τ

variable (h : ExitLaw τ)
include h

theorem int_bb {b : ℝ} (hb : b ≤ 1 / 32) : Integrable (fun x => Real.exp (b * x)) τ := h.int_exp hb

theorem phi_nonneg : 0 ≤ phi τ := integral_nonneg fun _ => (Real.exp_pos _).le

theorem int_min : Integrable (fun x => min (Real.exp (bb * x)) (Real.exp bb) - 1) τ := by
  have := h.prob
  refine Integrable.sub ?_ (integrable_const _)
  refine (integrable_const (Real.exp bb)).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (le_min (Real.exp_pos _).le (Real.exp_pos _).le)]
  exact min_le_right _ _

theorem gain_pos : 0 < gain τ := by
  have := h.prob
  have hp : ∀ᵐ x ∂τ, 0 < min (Real.exp (bb * x)) (Real.exp bb) - 1 := h.pos.mono fun x hx =>
    sub_pos.2 (lt_min (Real.one_lt_exp_iff.2 (mul_pos bb_pos hx)) (Real.one_lt_exp_iff.2 bb_pos))
  unfold gain
  rw [integral_pos_iff_support_of_nonneg_ae (hp.mono fun x hx => hx.le) (int_min h)]
  have : τ (Function.support fun x => min (Real.exp (bb * x)) (Real.exp bb) - 1) = τ univ :=
    measure_congr (hp.mono fun x hx => propext ⟨fun _ => trivial, fun _ => hx.ne'⟩)
  rw [this, measure_univ]
  exact one_pos

/-- One step with a bounded increasing function gains. -/
theorem step_vv {y : ℝ} (hy : 0 ≤ y) : ∫ x, vv (y - x) ∂τ ≤ vv y - gain τ * Real.exp (-bb * y) := by
  have := h.prob
  have hi : Integrable (fun x => vv (y - x)) τ :=
    (integrable_const (Real.exp bb)).mono' (measurable_vv.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (vv_nonneg _)]; exact vv_le _)
  have h2 : ∫ x, (vv y - (min (Real.exp (bb * x)) (Real.exp bb) - 1) * Real.exp (-bb * y)) ∂τ = vv y - gain τ * Real.exp (-bb * y) := by
    rw [integral_sub (integrable_const _) ((int_min h).mul_const _), integral_mul_const]
    simp [gain]
  rw [← h2]
  refine integral_mono hi ((integrable_const _).sub ((int_min h).mul_const _)) fun x => ?_
  have e1 : Real.exp (-bb * y) ≤ 1 := Real.exp_le_one_iff.2 (by have := mul_nonneg bb_pos.le hy; linarith)
  have e2 : (1 : ℝ) ≤ Real.exp bb := Real.one_le_exp bb_pos.le
  have e3 : min (Real.exp (-bb * y)) (Real.exp bb) = Real.exp (-bb * y) := min_eq_left (e1.trans e2)
  have e4 : Real.exp (-bb * (y - x)) = Real.exp (bb * x) * Real.exp (-bb * y) := by rw [← Real.exp_add]; congr 1; ring
  have e5 : min (Real.exp (bb * x)) (Real.exp bb) * Real.exp (-bb * y) ≤ min (Real.exp (-bb * (y - x))) (Real.exp bb) := by
    refine le_min ?_ ?_
    · rw [e4]; exact mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.exp_pos _).le
    · calc _ ≤ Real.exp bb * 1 := mul_le_mul (min_le_right _ _) e1 (Real.exp_pos _).le (Real.exp_pos _).le
        _ = _ := mul_one _
  show vv (y - x) ≤ vv y - _
  unfold vv
  rw [e3]
  linarith

theorem lint_vv (y : ℝ) {D : ℝ} (hD : 0 ≤ D) : ∫⁻ x, ENNReal.ofReal (D * vv (y - x)) ∂τ = ENNReal.ofReal (D * ∫ x, vv (y - x) ∂τ) := by
  have := h.prob
  have hi : Integrable (fun x => vv (y - x)) τ :=
    (integrable_const (Real.exp bb)).mono' (measurable_vv.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (vv_nonneg _)]; exact vv_le _)
  rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hi.const_mul D) (ae_of_all _ fun x => mul_nonneg hD (vv_nonneg _))]

theorem lint_exp (t : ℝ) {C : ℝ} (hC : 0 ≤ C) :
    ∫⁻ x, ENNReal.ofReal (C * Real.exp (-bb * (t - x))) ∂τ = ENNReal.ofReal (C * (phi τ * Real.exp (-bb * t))) := by
  have e : ∀ x, C * Real.exp (-bb * (t - x)) = (C * Real.exp (-bb * t)) * Real.exp (bb * x) := fun x => by
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  simp only [e]
  rw [← ofReal_integral_eq_lintegral_ofReal ((int_bb h (by unfold bb; norm_num)).const_mul _)
    (ae_of_all _ fun x => by positivity), integral_const_mul]
  congr 1
  unfold phi; ring

/-- The constant in front of `vv`. -/
def DD (τ : Measure ℝ) : ℝ := 2 * phi τ / gain τ
omit h in
theorem DD_nonneg (h : ExitLaw τ) : 0 ≤ DD τ := div_nonneg (mul_nonneg two_pos.le (phi_nonneg h)) (gain_pos h).le

/-- Above the level `u`. -/
theorem super_above {t u : ℝ} (hu : u ≤ t) :
    ∫⁻ x, (ENNReal.ofReal (wt (t - x)) + ENNReal.ofReal (DD τ * Real.exp (-bb * u) * vv (t - u - x) + Real.exp (-bb * (t - x)))) ∂τ ≤
      ENNReal.ofReal (DD τ * Real.exp (-bb * u) * vv (t - u) + Real.exp (-bb * t)) := by
  have hD : 0 ≤ DD τ * Real.exp (-bb * u) := mul_nonneg (DD_nonneg h) (Real.exp_pos _).le
  have hg := gain_pos h
  calc _ ≤ ∫⁻ x, (ENNReal.ofReal (2 * Real.exp (-bb * (t - x))) + ENNReal.ofReal (DD τ * Real.exp (-bb * u) * vv (t - u - x))) ∂τ := by
        refine lintegral_mono fun x => ?_
        rw [← ENNReal.ofReal_add (wt_nonneg _) (add_nonneg (mul_nonneg hD (vv_nonneg _)) (Real.exp_pos _).le),
          ← ENNReal.ofReal_add (by positivity) (mul_nonneg hD (vv_nonneg _))]
        exact ENNReal.ofReal_le_ofReal (by linarith [wt_le (t - x)])
    _ = ENNReal.ofReal (2 * (phi τ * Real.exp (-bb * t))) + ENNReal.ofReal (DD τ * Real.exp (-bb * u) * ∫ x, vv (t - u - x) ∂τ) := by
        rw [lintegral_add_left (by fun_prop), lint_exp h t two_pos.le, lint_vv h _ hD]
    _ ≤ ENNReal.ofReal (2 * (phi τ * Real.exp (-bb * t))) +
          ENNReal.ofReal (DD τ * Real.exp (-bb * u) * (vv (t - u) - gain τ * Real.exp (-bb * (t - u)))) := by
        gcongr
        exact step_vv h (sub_nonneg.2 hu)
    _ ≤ _ := by
        have e : DD τ * Real.exp (-bb * u) * (gain τ * Real.exp (-bb * (t - u))) = 2 * (phi τ * Real.exp (-bb * t)) := by
          have : Real.exp (-bb * u) * Real.exp (-bb * (t - u)) = Real.exp (-bb * t) := by rw [← Real.exp_add]; congr 1; ring
          rw [← this]; unfold DD; field_simp
        have h0 : 0 ≤ DD τ * Real.exp (-bb * u) * (vv (t - u) - gain τ * Real.exp (-bb * (t - u))) := by
          refine mul_nonneg hD (le_trans (integral_nonneg fun x => vv_nonneg _) (step_vv h (sub_nonneg.2 hu)))
        rw [← ENNReal.ofReal_add (mul_nonneg two_pos.le (mul_nonneg (phi_nonneg h) (Real.exp_pos _).le)) h0]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [mul_sub, e]
        linarith [Real.exp_pos (-bb * t)]

/-- The supersolution for all cells. -/
theorem super_all (t : ℝ) : ∫⁻ x, (ENNReal.ofReal (wt (t - x)) + ENNReal.ofReal (DD τ * vv (t - x))) ∂τ ≤ ENNReal.ofReal (DD τ * vv t) := by
  have := h.prob
  have hD := DD_nonneg h
  have hg := gain_pos h
  rcases le_or_gt 0 t with ht | ht
  · calc _ ≤ ∫⁻ x, (ENNReal.ofReal (1 * Real.exp (-bb * (t - x))) + ENNReal.ofReal (DD τ * vv (t - x))) ∂τ := by
          refine lintegral_mono fun x => add_le_add (ENNReal.ofReal_le_ofReal ?_) le_rfl
          rw [one_mul]; exact wt_le _
      _ = ENNReal.ofReal (1 * (phi τ * Real.exp (-bb * t))) + ENNReal.ofReal (DD τ * ∫ x, vv (t - x) ∂τ) := by
          rw [lintegral_add_left (by fun_prop), lint_exp h t zero_le_one, lint_vv h _ hD]
      _ ≤ _ := by
          rw [← ENNReal.ofReal_add (mul_nonneg zero_le_one (mul_nonneg (phi_nonneg h) (Real.exp_pos _).le))
            (mul_nonneg hD (integral_nonneg fun x => vv_nonneg _))]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 := mul_le_mul_of_nonneg_left (step_vv h ht) hD
          have e : DD τ * (gain τ * Real.exp (-bb * t)) = 2 * (phi τ * Real.exp (-bb * t)) := by unfold DD; field_simp
          have h2 := mul_nonneg (phi_nonneg h) (Real.exp_pos (-bb * t)).le
          rw [mul_sub, e] at h1
          linarith
  · calc _ ≤ ∫⁻ _, ENNReal.ofReal (DD τ * vv t) ∂τ := by
          refine lintegral_mono_ae (h.nonneg.mono fun x hx => ?_)
          have : wt (t - x) = 0 := if_neg (by linarith)
          rw [this, ENNReal.ofReal_zero, zero_add]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (vv_mono (by linarith)) hD)
      _ = _ := by simp

/-- Contraction. -/
theorem contraction : ∃ q : ℝ≥0∞, q < 1 ∧ ∀ t : ℝ, ∫⁻ x, ENNReal.ofReal (Real.exp (t - x)) ∂τ = q * ENNReal.ofReal (Real.exp t) := by
  have := h.prob
  refine ⟨∫⁻ x, ENNReal.ofReal (Real.exp (-x)) ∂τ, ?_, fun t => ?_⟩
  · have hm : AEMeasurable (fun x => ENNReal.ofReal (Real.exp (-x))) τ := by fun_prop
    have h1 : ∀ᵐ x ∂τ, ENNReal.ofReal (Real.exp (-x)) < 1 := h.pos.mono fun x hx => by
      rw [ENNReal.ofReal_lt_one]; exact Real.exp_lt_one_iff.2 (by linarith)
    have hf : ∫⁻ x, ENNReal.ofReal (Real.exp (-x)) ∂τ ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top ((lintegral_mono_ae (h1.mono fun x hx => hx.le)).trans (by simp))
    calc _ < ∫⁻ _, 1 ∂τ := lintegral_strict_mono (IsProbabilityMeasure.ne_zero τ) aemeasurable_const hf h1
      _ = 1 := by simp
  · rw [← lintegral_mul_const _ (by fun_prop)]
    refine lintegral_congr fun x => ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2; ring

/-- The chance that the next drop is larger than `t`, for `t ≥ 0`. -/
def psi (τ : Measure ℝ) (t : ℝ) : ℝ≥0∞ := if 0 ≤ t then τ (Ioi t) else 0

omit h in
theorem measurable_psi (τ : Measure ℝ) : Measurable (psi τ) :=
  Measurable.ite measurableSet_Ici (Antitone.measurable fun _ _ h => measure_mono (Ioi_subset_Ioi h)) measurable_const

theorem psi_le (t : ℝ) : psi τ t ≤ ENNReal.ofReal (phi τ) * ENNReal.ofReal (wt t) := by
  unfold psi wt
  split_ifs with ht
  · rw [← ENNReal.ofReal_mul (phi_nonneg h)]
    calc τ (Ioi t) = ∫⁻ x, (Ioi t).indicator 1 x ∂τ := (lintegral_indicator_one measurableSet_Ioi).symm
      _ ≤ ∫⁻ x, ENNReal.ofReal (1 * Real.exp (-bb * (t - x))) ∂τ := by
          refine lintegral_mono fun x => ?_
          by_cases hx : x ∈ Ioi t
          · rw [indicator_of_mem hx, Pi.one_apply, ← ENNReal.ofReal_one, one_mul]
            refine ENNReal.ofReal_le_ofReal (Real.one_le_exp ?_)
            have := mul_nonneg bb_pos.le (sub_nonneg.2 (le_of_lt hx)); linarith
          · rw [indicator_of_notMem hx]; exact bot_le
      _ = _ := by rw [lint_exp h t zero_le_one, one_mul]
  · exact bot_le

/-- Total mass of the crossing function. -/
theorem lint_psi : ∫⁻ t, psi τ t = ENNReal.ofReal (Real.pi ^ 2) := by
  have hl := lintegral_eq_lintegral_meas_lt τ (f := fun x : ℝ => x) h.nonneg aemeasurable_id'
  rw [← h.mean, hl, ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr_ae ?_
  filter_upwards [(measure_eq_zero_iff_ae_notMem.1 (measure_singleton (0 : ℝ)) : ∀ᵐ t : ℝ, t ∉ ({0} : Set ℝ))] with t ht
  have ht : t ≠ 0 := ht
  unfold psi
  by_cases h0 : 0 < t
  · rw [if_pos h0.le, indicator_of_mem (mem_Ioi.2 h0)]; rfl
  · rw [if_neg (fun h' => h0 (lt_of_le_of_ne h' ht.symm)), indicator_of_notMem (by simpa using h0)]

/-- One step of the indicator of the half-line. -/
theorem psi_step (t : ℝ) : psi τ t + ∫⁻ x, (Ici (0 : ℝ)).indicator 1 (t - x) ∂τ = (Ici (0 : ℝ)).indicator 1 t := by
  have hp := h.prob
  have e : ∫⁻ x, (Ici (0 : ℝ)).indicator (1 : ℝ → ℝ≥0∞) (t - x) ∂τ = τ (Iic t) := by
    rw [← lintegral_indicator_one measurableSet_Iic]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ≤ t
    · rw [indicator_of_mem (mem_Ici.2 (sub_nonneg.2 hx)), indicator_of_mem (mem_Iic.2 hx)]; rfl
    · rw [indicator_of_notMem (by simpa using hx), indicator_of_notMem (by simpa using hx)]
  rw [e]
  unfold psi
  split_ifs with ht
  · rw [indicator_of_mem (mem_Ici.2 ht), Pi.one_apply, add_comm, ← compl_Iic, measure_add_measure_compl measurableSet_Iic, measure_univ]
  · rw [indicator_of_notMem (by simpa using ht), zero_add]
    refine measure_eq_zero_iff_ae_notMem.2 (h.nonneg.mono fun x hx hx' => ht (le_trans hx hx'))

#print axioms super_above
end CriticalFK.P618
