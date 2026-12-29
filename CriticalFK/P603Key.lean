import CriticalFK.P603Camp
import CriticalFK.P603Per

/-! P603, **the disk of perimeter `l` seen from an area mark, root at 1**, is the free field with three insertions, weighted by a power of its perimeter. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Real
namespace CriticalFK.P603
open MoT MoT.Anc MoT.S03F1 MoT.S03A5 CriticalFK.S49 CriticalFK.S04

variable {γ : ℝ}

/-- The exponent of the perimeter. -/
def ee (γ : ℝ) : ℝ := 2 / γ * (Q γ - 2 * γ)

theorem Q_mul (h : γ ≠ 0) : Q γ * γ = 2 + γ ^ 2 / 2 := by unfold Q QuantumZipper.Qc; field_simp

theorem ee_ne (hγ : Subcritical γ) : ee γ ≠ 0 := by
  have h0 := (P90.sub_mem hγ).1
  have h1 : 8 / 3 < γ ^ 2 := (Real.sqrt_lt' h0).1 hγ.1
  have h2 := Q_mul h0.ne'
  have h3 : Q γ - 2 * γ < 0 := by nlinarith
  exact mul_ne_zero (div_ne_zero two_ne_zero h0.ne') h3.ne

theorem half_ee (h : γ ≠ 0) : γ / 2 * ee γ = Q γ - 2 * γ := by unfold ee; field_simp

theorem exponent_ee (h : γ ≠ 0) : exponent γ = ee γ + 2 := by unfold exponent drift ee; field_simp; ring

/-- The result for one field: perimeter weight, and the perimeter made `l`. -/
def Kr (γ l : ℝ) (G : PField × ℂ → ℝ≥0∞) (q : PField × ℂ) : ℝ≥0∞ := ENNReal.ofReal (Pr γ q.1 ^ ee γ) * G (withPerim γ l q.1, q.2)

/-- The same, with the constant cut to an interval by a test function. -/
def Kc (γ l : ℝ) (ρ : Test pWin) (G : PField × ℂ → ℝ≥0∞) (q : PField × ℂ) : ℝ≥0∞ := (Icc (0 : ℝ) 1).indicator 1 (q.1 ρ) * Kr γ l G q

variable {G : PField × ℂ → ℝ≥0∞}

theorem measurable_Kr (hγ : γ ≠ 2) (l : ℝ) (hG : Measurable G) : Measurable (Kr γ l G) :=
  (((measurable_Pr hγ).comp measurable_fst).pow_const _).ennreal_ofReal.mul
    (hG.comp (((measurable_withPerim hγ l).comp measurable_fst).prodMk measurable_snd))

theorem measurable_Kc (hγ : γ ≠ 2) (l : ℝ) (ρ : Test pWin) (hG : Measurable G) : Measurable (Kc γ l ρ G) :=
  (((measurable_one.indicator measurableSet_Icc).comp ((measurable_eval ρ).comp measurable_fst))).mul (measurable_Kr hγ l hG)

/-- All constants for one field. -/
theorem all_const (hγ : Subcritical γ) {l : ℝ} (hl : 0 < l) {ρ : Test pWin} (hρ : ∫ z, ρ z = 1) (k : PField) (y : ℂ) :
    ∫⁻ u : ℝ, ex ((γ - (Q γ - γ)) * u) * Kc γ l ρ G (IGBlueprint.shift k u, y) = Kr γ l G (k, y) := by
  have h0 := (P90.sub_mem hγ).1.ne'
  have h2 := hγ.2.ne
  have e : ∀ u : ℝ, ex ((γ - (Q γ - γ)) * u) * Kc γ l ρ G (IGBlueprint.shift k u, y) = (Icc (0 : ℝ) 1).indicator 1 (k ρ + u) * Kr γ l G (k, y) := fun u => by
    unfold Kc Kr
    try simp only []
    rw [shift_eval, hρ, mul_one, mul_left_comm]
    congr 1
    rw [Pr_shift h2]
    rcases (Pr_nonneg (γ := γ) k).eq_or_lt with h | h
    · rw [← h, mul_zero, Real.zero_rpow (ee_ne hγ), ENNReal.ofReal_zero, zero_mul, zero_mul, mul_zero]
    · rw [withPerim_shift h2 h0 h hl, Real.mul_rpow (Real.exp_pos _).le h.le, ENNReal.ofReal_mul (Real.rpow_nonneg (Real.exp_pos _).le _), ← Real.exp_mul,
        ← mul_assoc, ← mul_assoc]
      have : ex ((γ - (Q γ - γ)) * u) * ENNReal.ofReal (Real.exp (γ / 2 * u * ee γ)) = 1 := by
        show ex _ * ex _ = 1
        rw [← ex_add, show (γ - (Q γ - γ)) * u + γ / 2 * u * ee γ = 0 by linear_combination u * half_ee h0, ex_zero]
      rw [this, one_mul]
  simp only [e]
  have mI : Measurable fun u : ℝ => (Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ≥0∞) (k ρ + u) :=
    (measurable_one.indicator measurableSet_Icc).comp (measurable_const.add measurable_id)
  rw [lintegral_mul_const _ mI]
  have : ∫⁻ u : ℝ, (Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ≥0∞) (k ρ + u) = 1 := by
    rw [lintegral_add_left_eq_self (fun u => (Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ≥0∞) u) (k ρ), lintegral_indicator_one measurableSet_Icc]
    simp
  rw [this, one_mul]

/-- The bead side. -/
theorem bead_side (hγ : Subcritical γ) {l : ℝ} (hl : 0 < l) {ρ : Test pWin} (hρ : ∫ z, ρ z = 1) (hG : Measurable G) :
    ∫⁻ h, ∫⁻ w, mkA γ (Kc γ l ρ G) (h, w) ∂qArea γ h ∂beadMeasure γ (Q γ - γ) =
      ENNReal.ofReal (Q γ - γ) * ∫⁻ ω, ∫⁻ w, Kr γ l G (Tm γ (Xw γ ω, w), yy w) ∂qArea γ (Xw γ ω) ∂stripNoiseLaw := by
  have hm := P90.sub_mem hγ
  have ha : 0 < Q γ - γ := P90.drift_pos hm
  have mK := measurable_Kc hγ.2.ne l ρ hG
  obtain ⟨κ, k1, k2⟩ := exists_area γ
  have mF : Measurable fun h => ∫⁻ w, mkA γ (Kc γ l ρ G) (h, w) ∂qArea γ h := by
    have h : Measurable fun h => ∫⁻ x, mkA γ (Kc γ l ρ G) (h, x) ∂κ h := (measurable_mkA mK γ).lintegral_kernel_prod_right'
    simp only [k2] at h
    exact h
  rw [bead_lint2 hm mF, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr_ae ?_
  filter_upwards [Xw_good hm] with ω hω
  have hκ : SFinite (qArea γ (Xw γ ω)) := by rw [← k2]; infer_instance
  have m1 : Measurable fun q : ℝ × ℂ => ex ((γ - (Q γ - γ)) * q.1) * Kc γ l ρ G (IGBlueprint.shift (Tm γ (Xw γ ω, q.2)) q.1, yy q.2) :=
    (measurable_ex.comp (measurable_fst.const_mul _)).mul (mK.comp ((measurable_shift2.comp
      (((measurable_Tm γ).comp (measurable_const.prodMk measurable_snd)).prodMk measurable_fst)).prodMk (measurable_yy.comp measurable_snd)))
  have e : ∀ m : ℝ, ENNReal.ofReal ((Q γ - γ) * Real.exp (-((Q γ - γ) * m))) *
        ∫⁻ w, mkA γ (Kc γ l ρ G) (IGBlueprint.shift (Xw γ ω) m, w) ∂qArea γ (IGBlueprint.shift (Xw γ ω) m) =
      ENNReal.ofReal (Q γ - γ) * ∫⁻ w, ex ((γ - (Q γ - γ)) * m) * Kc γ l ρ G (IGBlueprint.shift (Tm γ (Xw γ ω, w)) m, yy w) ∂qArea γ (Xw γ ω) := fun m => by
    simp only [mkA_shift]
    rw [area_int hm hω, ENNReal.ofReal_mul ha.le, mul_assoc, ← mul_assoc (ENNReal.ofReal (Real.exp _)), lintegral_const_mul' _ _ (ex_ne_top _)]
    congr 2
    show ex _ * ex _ = _
    rw [← ex_add]; congr 1; ring
  simp only [e]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_lintegral_swap m1.aemeasurable]
  congr 1
  exact lintegral_congr fun w => all_const hγ hl hρ _ _

/-- The free side. -/
theorem free_side (hγ : Subcritical γ) {l : ℝ} (hl : 0 < l) {ρ : Test pWin} (hρ : ∫ z, ρ z = 1) (hG : Measurable G) (y : ℂ) :
    Nm γ (Kc γ l ρ G) y = ∫⁻ h, Kr γ l G (h + regular pWin (ins3 γ y), y) ∂freeP := by
  have mK := measurable_Kc hγ.2.ne l ρ hG
  have m1 : Measurable fun q : ℝ × PField => ex ((γ - (Q γ - γ)) * q.1) * Kc γ l ρ G (IGBlueprint.shift (q.2 + regular pWin (ins3 γ y)) q.1, y) :=
    (measurable_ex.comp (measurable_fst.const_mul _)).mul (mK.comp ((measurable_shift2.comp
      (((Lib.N25_2.measurable_add_fld _).comp measurable_snd).prodMk measurable_fst)).prodMk measurable_const))
  unfold Nm
  simp only [← lintegral_const_mul' _ _ (ex_ne_top _)]
  rw [lintegral_lintegral_swap m1.aemeasurable]
  exact lintegral_congr fun h => all_const hγ hl hρ _ _

/-- The disk side. -/
theorem disk_side (hγ : Subcritical γ) {l : ℝ} (hl : 0 < l) (hG : Measurable G) :
    ∫⁻ d, G (discOf γ d, farEnd d.2) ∂markedDisk γ l =
      (ENNReal.ofReal (2 * (2 - γ)))⁻¹ * ((perimeterMoment γ)⁻¹ * (ENNReal.ofReal (l ^ 2 * boundaryScale γ ^ (-exponent γ)) *
        ∫⁻ ω, ∫⁻ w, Kr γ l G (Tm γ (Xw γ ω, w), yy w) ∂qArea γ (Xw γ ω) ∂stripNoiseLaw)) := by
  have hm := P90.sub_mem hγ
  have h0 := hm.1.ne'
  have hb : 0 < boundaryScale γ := by
    have h := (P90.scale_spec hγ).1
    unfold boundaryScale; simpa [hγ.2.ne] using h
  rw [disk_lint hγ l hG, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 2
  refine lintegral_congr_ae ?_
  filter_upwards [Xw_perim hγ hl, P90.perimeter_bead hm] with ω h1 h2
  unfold Rd
  have hv : 0 < perimeter γ (P90.bead γ ω) / gap γ := div_pos h2.1 (P90.gap_pos hm)
  set v := perimeter γ (P90.bead γ ω) / gap γ with hvd
  set m := ms γ l ω with hmd
  have em : γ / 2 * m = Real.log l - Real.log (boundaryScale γ) - Real.log v := by
    rw [hmd, ms, perimeterShift, h2.2, ENNReal.toReal_ofReal hv.le, Real.log_div (by positivity) hv.ne', Real.log_div hl.ne' hb.ne']
    field_simp
  have e1 : ∫⁻ w, G (IGBlueprint.shift (Tm γ (Xw γ ω, w)) m, yy w) ∂qArea γ (Xw γ ω) =
      ∫⁻ w, G (withPerim γ l (Tm γ (Xw γ ω, w)), yy w) ∂qArea γ (Xw γ ω) := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_iff.2 (area_props γ (Xw γ ω)).1] with w hw
    unfold withPerim
    rw [show (perim γ (Tm γ (Xw γ ω, w))).toReal = _ from h1 w hw]
    congr 3
    have : l / (l * Real.exp (-(γ / 2 * m))) = Real.exp (γ / 2 * m) := by rw [Real.exp_neg]; field_simp
    rw [this, Real.log_exp]; field_simp
  have e2 : ∫⁻ w, Kr γ l G (Tm γ (Xw γ ω, w), yy w) ∂qArea γ (Xw γ ω) =
      ENNReal.ofReal ((l * Real.exp (-(γ / 2 * m))) ^ ee γ) * ∫⁻ w, G (withPerim γ l (Tm γ (Xw γ ω, w)), yy w) ∂qArea γ (Xw γ ω) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_iff.2 (area_props γ (Xw γ ω)).1] with w hw
    unfold Kr
    try simp only []
    rw [h1 w hw]
  rw [e1, e2, ← mul_assoc, ← mul_assoc]
  congr 1
  unfold perimeterPower
  rw [h2.2, ENNReal.ofReal_rpow_of_pos hv, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hlm : 0 < l * Real.exp (-(γ / 2 * m)) := by positivity
  rw [Real.rpow_def_of_pos hv, Real.rpow_def_of_pos hb, Real.rpow_def_of_pos hlm, Real.log_mul hl.ne' (Real.exp_pos _).ne', Real.log_exp,
    show l ^ 2 = Real.exp (2 * Real.log l) by rw [two_mul, Real.exp_add, Real.exp_log hl, sq], ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, exponent_ee h0]
  congr 1
  linear_combination (ee γ + 2) * em

/-- **The disk seen from an area mark**, root at 1. -/
theorem disk_free (hγ : Subcritical γ) : ∃ C : ℝ, 0 < C ∧ ∀ l : ℝ, 0 < l → ∀ G : PField × ℂ → ℝ≥0∞, Measurable G →
    ∫⁻ d, G (discOf γ d, farEnd d.2) ∂markedDisk γ l =
      ENNReal.ofReal (C * l ^ 2) * circ fun y => ex (-(γ ^ 2 / 2 * Real.log ‖1 - y‖)) * ∫⁻ h, Kr γ l G (h + regular pWin (ins3 γ y), y) ∂freeP := by
  have hm := P90.sub_mem hγ
  have ha : 0 < Q γ - γ := P90.drift_pos hm
  have hb : 0 < boundaryScale γ := by
    have h := (P90.scale_spec hγ).1
    unfold boundaryScale; simpa [hγ.2.ne] using h
  have hM := P90.moment_pos hm
  have hM' : 0 < (perimeterMoment γ).toReal := ENNReal.toReal_pos hM.1.ne' hM.2.ne
  have hc : 0 < 2 * (2 - γ) := by linarith [hγ.2]
  have hbp : 0 < boundaryScale γ ^ (-exponent γ) := Real.rpow_pos_of_pos hb _
  refine ⟨(2 * (2 - γ))⁻¹ * ((perimeterMoment γ).toReal⁻¹ * (boundaryScale γ ^ (-exponent γ) * ((Q γ - γ)⁻¹ * ((Q γ - γ)⁻¹ * (1 / 2))))),
    by positivity, fun l hl G hG => ?_⟩
  obtain ⟨ρ, hρ⟩ := mass_p
  have h1 := bead_side hγ hl hρ hG
  rw [bead_free hm ha (measurable_Kc hγ.2.ne l ρ hG)] at h1
  simp only [free_side hγ hl hρ hG] at h1
  set Z := ∫⁻ ω, ∫⁻ w, Kr γ l G (Tm γ (Xw γ ω, w), yy w) ∂qArea γ (Xw γ ω) ∂stripNoiseLaw
  set Y := circ fun y => ex (-(γ ^ 2 / 2 * Real.log ‖1 - y‖)) * ∫⁻ h, Kr γ l G (h + regular pWin (ins3 γ y), y) ∂freeP
  have h2 : Z = ENNReal.ofReal ((Q γ - γ)⁻¹ * ((Q γ - γ)⁻¹ * (1 / 2))) * Y := by
    rw [ENNReal.ofReal_mul (inv_pos.2 ha).le, mul_assoc, h1, ← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.2 ha).le, inv_mul_cancel₀ ha.ne',
      ENNReal.ofReal_one, one_mul]
  rw [disk_side hγ hl hG]
  change _ * (_ * (_ * Z)) = _ * Y
  rw [h2, ← ENNReal.ofReal_inv_of_pos hc, ← ENNReal.ofReal_toReal hM.2.ne, ← ENNReal.ofReal_inv_of_pos hM',
    ← mul_assoc (ENNReal.ofReal (l ^ 2 * _)), ← ENNReal.ofReal_mul (by positivity), ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [ENNReal.toReal_ofReal hM'.le]
  ring

end CriticalFK.P603
