import CriticalFK.P433Fx

/-! P433, part Z: length and area of the tagged field in the zoomed chart, against those of the bead. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.For MoT.Sk24t MoT.S24BRB MoT.S24N9A
open MoT.S04L4 (dil)
open CriticalFK.P283 (hl)
open scoped ENNReal NNReal unitInterval
namespace CriticalFK.P433

variable {η a L : ℝ}

/-- The zoomed measures. -/
def zL (η L : ℝ) (k : HField) : Measure ℝ := (ln η k).map fun t => (t - Real.exp 1) / Real.exp (-L)
def zA (η L : ℝ) (k : HField) : Measure ℂ := (ar η k).map fun z => (z - (Real.exp 1 : ℝ)) / (Real.exp (-L) : ℝ)

theorem meas_zl (L : ℝ) : Measurable fun t : ℝ => (t - Real.exp 1) / Real.exp (-L) := by fun_prop
theorem meas_za (L : ℝ) : Measurable fun z : ℂ => (z - (Real.exp 1 : ℝ)) / (Real.exp (-L) : ℝ) := by fun_prop

theorem zL_apply (η L : ℝ) (k : HField) {B : Set ℝ} (hB : MeasurableSet B) : zL η L k B = ln η k (tg L '' B) := by
  rw [zL, Measure.map_apply (meas_zl L) hB]
  congr 1
  have h0 := (Real.exp_pos (-L)).ne'
  ext t
  constructor
  · intro h
    refine ⟨_, h, ?_⟩
    show Real.exp (-L) * ((t - Real.exp 1) / Real.exp (-L)) + Real.exp 1 = t
    field_simp; ring
  · rintro ⟨x, hx, rfl⟩
    show (Real.exp (-L) * x + Real.exp 1 - Real.exp 1) / Real.exp (-L) ∈ B
    rwa [add_sub_cancel_right, mul_div_cancel_left₀ _ h0]

theorem zA_apply (η L : ℝ) (k : HField) {B : Set ℂ} (hB : MeasurableSet B) :
    zA η L k B = ar η k (affChart (Real.exp (-L)) (Real.exp 1) '' B) := by
  rw [zA, Measure.map_apply (meas_za L) hB]
  congr 1
  have h0 : ((Real.exp (-L) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos (-L)).ne'
  ext t
  constructor
  · intro h
    refine ⟨_, h, ?_⟩
    show ((Real.exp (-L) : ℝ) : ℂ) * ((t - (Real.exp 1 : ℝ)) / (Real.exp (-L) : ℝ)) + (Real.exp 1 : ℝ) = t
    rw [mul_div_cancel₀ _ h0]; ring
  · rintro ⟨x, hx, rfl⟩
    show (((Real.exp (-L) : ℝ) : ℂ) * x + (Real.exp 1 : ℝ) - (Real.exp 1 : ℝ)) / (Real.exp (-L) : ℝ) ∈ B
    rwa [add_sub_cancel_right, mul_div_cancel_left₀ _ h0]

/-- Densities near 1. -/
theorem sand {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ} {s : ℝ} {B : Set X} (hB : MeasurableSet B) (h : ∀ x ∈ B, |f x| ≤ s) :
    ∫⁻ x in B, ENNReal.ofReal (Real.exp (f x)) ∂μ ≤ ENNReal.ofReal (Real.exp s) * μ B ∧
      μ B ≤ ENNReal.ofReal (Real.exp s) * ∫⁻ x in B, ENNReal.ofReal (Real.exp (f x)) ∂μ := by
  constructor
  · refine (setLIntegral_mono measurable_const fun x hx => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (abs_le.1 (h x hx)).2)).trans ?_
    rw [setLIntegral_const]
  · have h1 : ENNReal.ofReal (Real.exp (-s)) * μ B ≤ ∫⁻ x in B, ENNReal.ofReal (Real.exp (f x)) ∂μ := by
      rw [← setLIntegral_const]
      exact setLIntegral_mono' hB fun x hx => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith [(abs_le.1 (h x hx)).1]))
    refine le_trans (le_of_eq ?_) (mul_le_mul_right h1 _)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; simp

/-- **Length.** -/
theorem zl_sand (hη : η ∈ Ioo (0 : ℝ) 2) {k κ : HField} (H : Sk03.EdgeGood η {0}ᶜ k) (Hκ : Sk03.EdgeGood η {0}ᶜ κ) {w : ℂ → ℝ}
    (hw : ContinuousOn w (points (WL L) ∪ onLine (JL L))) (e : zoomFld η L k = restrictField (WL L) κ + regular (WL L) w)
    {B : Set ℝ} (hB : B ⊆ JL L) (mB : MeasurableSet B) {s : ℝ} (hs : ∀ x ∈ B, |w x| ≤ s) :
    zL η L k B ≤ ENNReal.ofReal (Real.exp s) * ln η κ B ∧ ln η κ B ≤ ENNReal.ofReal (Real.exp s) * zL η L k B := by
  have h := near_len hη H Hκ hw e hB mB
  have h1 := sand (μ := qLen η κ) (f := fun x : ℝ => η / 2 * w x) (s := s) mB fun x hx => by
    rw [abs_mul, abs_of_pos (half_pos hη.1)]
    nlinarith [hs x hx, abs_nonneg (w x), hη.1, hη.2]
  rw [← h] at h1
  rw [zL_apply η L k mB, ln_lt hη, ln_lt hη, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm, mul_left_comm _ (cL η)]
  exact ⟨mul_le_mul_right h1.1 _, mul_le_mul_right h1.2 _⟩

/-- **Area.** -/
theorem za_sand (hη : η ∈ Ioo (0 : ℝ) 2) {k κ : HField} (H : Sk03.AreaGood η k) (Hκ : Sk03.AreaGood η κ) {w : ℂ → ℝ}
    (hw : ContinuousOn w (points (WL L))) (e : zoomFld η L k = restrictField (WL L) κ + regular (WL L) w)
    {B : Set ℂ} (hB : B ⊆ points (WL L)) (mB : MeasurableSet B) {s : ℝ} (hs : ∀ x ∈ B, |w x| ≤ s) :
    zA η L k B ≤ ENNReal.ofReal (Real.exp (2 * s)) * ar η κ B ∧ ar η κ B ≤ ENNReal.ofReal (Real.exp (2 * s)) * zA η L k B := by
  have h := near_area hη H Hκ hw e hB mB
  have h1 := sand (μ := qArea η κ) (f := fun x : ℂ => η * w x) (s := 2 * s) mB fun x hx => by
    rw [abs_mul, abs_of_pos hη.1]
    nlinarith [hs x hx, abs_nonneg (w x), hη.1, hη.2]
  rw [← h] at h1
  rw [zA_apply η L k mB, ar_lt hη H, ar_lt hη Hκ, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm, mul_left_comm _ (cA η)]
  exact ⟨mul_le_mul_right h1.1 _, mul_le_mul_right h1.2 _⟩

/-! ## The error function -/

theorem dDr_mem (hη : η ∈ Ioo (3 / 2 : ℝ) 2) : dDr η ∈ Icc (0 : ℝ) 1 := by
  refine ⟨(dDr_pos ⟨by linarith [hη.1], hη.2⟩).le, ?_⟩
  rw [dDr_eq (by linarith [hη.1])]
  have : 2 / η ≤ 4 / 3 := by rw [div_le_iff₀ (by linarith [hη.1])]; linarith [hη.1]
  linarith [hη.1]

theorem log_bd {z : ℂ} (hz : ‖z‖ < 1) : |Real.log ‖1 + (Real.exp (-1) : ℂ) * z‖| ≤ 1 / 2 := by
  have hE : 2.7182818283 < Real.exp 1 := Real.exp_one_gt_d9
  have h1 : Real.exp (-1) < 0.368 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith [show ((0.368 : ℝ)⁻¹) < 2.7182818283 by norm_num]
  have h0 := Real.exp_pos (-1)
  have e1 : ‖(Real.exp (-1) : ℂ) * z‖ ≤ 0.368 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0.le]
    nlinarith [norm_nonneg z]
  have e2 := norm_add_le (1 : ℂ) ((Real.exp (-1) : ℂ) * z)
  have e3 := norm_sub_norm_le (1 : ℂ) (-((Real.exp (-1) : ℂ) * z))
  rw [norm_neg, sub_neg_eq_add, norm_one] at e3
  rw [norm_one] at e2
  set y := ‖1 + (Real.exp (-1) : ℂ) * z‖
  have hy : 0.632 ≤ y := by linarith
  have hy0 : 0 < y := by linarith
  refine abs_le.2 ⟨?_, ?_⟩
  · rw [Real.le_log_iff_exp_le hy0]
    have h2 : Real.exp (-(1 / 2)) * Real.exp (-(1 / 2)) = Real.exp (-1) := by rw [← Real.exp_add]; norm_num
    have h3 := Real.exp_pos (-(1 / 2))
    nlinarith
  · have := Real.log_le_sub_one_of_pos hy0
    linarith

theorem ep_le (ha : a ∈ Icc (0 : ℝ) 1) (hd : dDr η ∈ Icc (0 : ℝ) 1) (z : ℂ) : |ep a η z| ≤ 2 * |Real.log ‖1 + (Real.exp (-1) : ℂ) * z‖| := by
  unfold ep
  rw [abs_neg, abs_mul, abs_of_nonneg (add_nonneg ha.1 hd.1)]
  exact mul_le_mul_of_nonneg_right (by linarith [ha.2, hd.2]) (abs_nonneg _)

theorem cont_err {w : ℂ → ℝ} (hw : ContinuousOn w (Metric.ball 0 1)) (L : ℝ) :
    ContinuousOn (fun z => w ((Real.exp (-L) : ℂ) * z)) (points (WL L) ∪ onLine (JL L)) := by
  refine hw.comp (by fun_prop) fun z hz => ?_
  have h1 : ‖z‖ < Real.exp L := by
    rcases hz with hz | ⟨x, hx, rfl⟩
    · exact (S11ZA.mem_ballWin.1 hz).1
    · rw [Complex.norm_real]; exact hx.2
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_neg, inv_mul_lt_iff₀ (Real.exp_pos L), mul_one]
  exact h1

theorem bd_good (hη : η ∈ Ioo (0 : ℝ) 2) {d m : ℝ} {b : TwoSided} (hb : Continuous (hat 2 d b)) {Y : HField} (H : LG η Y) :
    Sk03.EdgeGood η {0}ᶜ (bd d η m b Y) ∧ Sk03.AreaGood η (bd d η m b Y) := by
  rw [bd_rad hb]
  exact ⟨(rd_edge hη (continuous_const.add hb) H).1, (rd_area hη (continuous_const.add hb) H).1⟩

end CriticalFK.P433
