import Mathlib
import MoT.POIADef

/-! P286, 4: averages over `(T-d, T)` of functions with the bound `κ t^(b-1)`, `d → 0`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open MoT.POIA (nexp)
open scoped ENNReal NNReal

namespace CriticalFK.P286

/-- The average over `(T-d,T)`. -/
def avg (d : ℝ) (M : ℝ → ℝ≥0∞) (T : ℝ) : ℝ≥0∞ := (ENNReal.ofReal d)⁻¹ * ∫⁻ t in Ioo (T - d) T, M t

/-- `e^{-T}`. -/
def ex (T : ℝ) : ℝ≥0∞ := nexp (ENNReal.ofReal T)

theorem meas_ex : Measurable ex := MoT.POIA.measurable_nexp.comp ENNReal.measurable_ofReal
theorem ex_le (T : ℝ) : ex T ≤ 1 := MoT.POIA.nexp_le_one _
theorem ex_eq {T : ℝ} (h : 0 ≤ T) : ex T = ENNReal.ofReal (Real.exp (-T)) := MoT.POIA.nexp_ofReal h

theorem ex_int : ∫⁻ T in Ioi 0, ex T = 1 := by
  rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun T => ENNReal.ofReal (Real.exp (-T))) fun T hT => ex_eq (le_of_lt hT),
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi 0) (.of_forall fun _ => (Real.exp_pos _).le), integral_exp_neg_Ioi_zero]
  simp

/-- Zero on the negative line, at most `κ t^(b-1)`. -/
structure Bd (b κ : ℝ) (M : ℝ → ℝ≥0∞) : Prop where
  meas : Measurable M
  neg : ∀ t ≤ 0, M t = 0
  le : ∀ t, 0 < t → M t ≤ ENNReal.ofReal (κ * t ^ (b - 1))

theorem meas_avg (d : ℝ) {M : ℝ → ℝ≥0∞} (hM : Measurable M) : Measurable (avg d M) := by
  have hS : MeasurableSet {q : ℝ × ℝ | q.1 - d < q.2 ∧ q.2 < q.1} :=
    (measurableSet_lt (measurable_fst.sub_const d) measurable_snd).inter (measurableSet_lt measurable_snd measurable_fst)
  have h : Measurable fun q : ℝ × ℝ => {q : ℝ × ℝ | q.1 - d < q.2 ∧ q.2 < q.1}.indicator (fun q => M q.2) q :=
    (hM.comp measurable_snd).indicator hS
  have e : avg d M = fun T => (ENNReal.ofReal d)⁻¹ * ∫⁻ t, {q : ℝ × ℝ | q.1 - d < q.2 ∧ q.2 < q.1}.indicator (fun q => M q.2) (T, t) := by
    funext T
    unfold avg
    rw [← lintegral_indicator measurableSet_Ioo]
    rfl
  rw [e]
  exact h.lintegral_prod_right'.const_mul _

variable {b κ : ℝ} {M : ℝ → ℝ≥0∞}

theorem Bd.lt_top (h : Bd b κ M) (t : ℝ) : M t < ⊤ := by
  rcases le_or_gt t 0 with ht | ht
  · rw [h.neg t ht]; exact ENNReal.zero_lt_top
  · exact (h.le t ht).trans_lt ENNReal.ofReal_lt_top

theorem Bd.locInt (h : Bd b κ M) (hb : 0 < b) (hκ : 0 ≤ κ) : LocallyIntegrable (fun t => (M t).toReal) volume := by
  have key : ∀ R : ℝ, 0 < R → IntegrableOn (fun t => (M t).toReal) (Icc (-R) R) := fun R hR => by
    have h1 : IntegrableOn (fun t : ℝ => κ * t ^ (b - 1)) (Ioc 0 R) :=
      ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := R) (r := b - 1) (by linarith)).1).const_mul κ
    have h2 : IntegrableOn (fun t => (M t).toReal) (Ioc 0 R) := by
      refine Integrable.mono' h1 h.meas.ennreal_toReal.aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => ?_)
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hκ (Real.rpow_nonneg ht.1.le _)) (h.le t ht.1)
    have h3 : IntegrableOn (fun t => (M t).toReal) (Icc (-R) 0) :=
      integrableOn_zero.congr_fun (fun t ht => by simp [h.neg t ht.2]) measurableSet_Icc
    rw [← Icc_union_Ioc_eq_Icc (by linarith : -R ≤ 0) hR.le]
    exact h3.union h2
  refine locallyIntegrable_iff.2 fun K hK => ?_
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  refine (key (max R 1) (by positivity)).mono_set (hR.trans ?_)
  rw [Real.closedBall_eq_Icc, zero_sub, zero_add]
  exact Icc_subset_Icc (neg_le_neg (le_max_left _ _)) (le_max_left _ _)

/-- The scale number `n`. -/
def dn (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
theorem dn_pos (n : ℕ) : 0 < dn n := by unfold dn; positivity
theorem dn_lim : Tendsto dn atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

theorem avg_eq (h : LocallyIntegrable (fun t => (M t).toReal) volume) (hf : ∀ t, M t < ⊤) {d : ℝ} (hd : 0 < d) (T : ℝ) :
    avg d M T = ENNReal.ofReal (d⁻¹ * ∫ t in (T - d)..T, (M t).toReal) := by
  have hi : IntegrableOn (fun t => (M t).toReal) (Ioo (T - d) T) := (h.integrableOn_isCompact isCompact_Icc).mono_set Ioo_subset_Icc_self
  unfold avg
  rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo, ENNReal.ofReal_mul (inv_pos.2 hd).le, ENNReal.ofReal_inv_of_pos hd,
    ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ => ENNReal.toReal_nonneg)]
  congr 1
  exact lintegral_congr fun t => (ENNReal.ofReal_toReal (hf t).ne).symm

/-- **Lebesgue differentiation.** -/
theorem Bd.tendsto (h : Bd b κ M) (hb : 0 < b) (hκ : 0 ≤ κ) : ∀ᵐ T : ℝ, Tendsto (fun n => avg (dn n) M T) atTop (𝓝 (M T)) := by
  have hl := h.locInt hb hκ
  filter_upwards [_root_.LocallyIntegrable.ae_hasDerivAt_integral hl] with T hT
  have h1 := (hasDerivAt_iff_tendsto_slope.1 (hT 0))
  have h2 : Tendsto (fun n => T - dn n) atTop (𝓝[≠] T) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun n => (sub_lt_self T (dn_pos n)).ne⟩
    have := (tendsto_const_nhds (x := T)).sub dn_lim
    rwa [sub_zero] at this
  have h3 := (ENNReal.continuous_ofReal.tendsto _).comp (h1.comp h2)
  rw [ENNReal.ofReal_toReal (h.lt_top T).ne] at h3
  refine h3.congr fun n => ?_
  have hii : ∀ x y : ℝ, IntervalIntegrable (fun t => (M t).toReal) volume x y := fun x y =>
    intervalIntegrable_iff.2 ((hl.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)
  rw [avg_eq hl h.lt_top (dn_pos n)]
  show ENNReal.ofReal (slope _ T (T - dn n)) = _
  congr 1
  rw [slope_def_field, ← intervalIntegral.integral_interval_sub_left (hii 0 T) (hii 0 (T - dn n))]
  set A := ∫ t in (0 : ℝ)..T, (M t).toReal
  set B := ∫ t in (0 : ℝ)..(T - dn n), (M t).toReal
  rw [show T - dn n - T = -dn n by ring, div_neg, ← neg_div, neg_sub, div_eq_inv_mul]

theorem Bd.avg_le (h : Bd b κ M) (hb1 : b < 1) (hκ : 0 ≤ κ) {s d T : ℝ} (hd : 0 < d) (hds : d ≤ s / 2) (hT : s < T) :
    avg d M T ≤ ENNReal.ofReal (κ * (s / 2) ^ (b - 1)) := by
  have h1 : ∫⁻ t in Ioo (T - d) T, M t ≤ ENNReal.ofReal (κ * (s / 2) ^ (b - 1)) * ENNReal.ofReal d := by
    refine (setLIntegral_mono measurable_const fun t ht => ?_).trans (b := ∫⁻ _ in Ioo (T - d) T, ENNReal.ofReal (κ * (s / 2) ^ (b - 1))) ?_
    · have h2 : s / 2 ≤ t := by linarith [ht.1]
      refine (h.le t (by linarith)).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hκ))
      exact Real.rpow_le_rpow_of_nonpos (by linarith) h2 (by linarith)
    · rw [setLIntegral_const, Real.volume_Ioo, sub_sub_cancel]
  have hd0 : ENNReal.ofReal d ≠ 0 := (ENNReal.ofReal_pos.2 hd).ne'
  unfold avg
  refine (mul_le_mul_right h1 _).trans (le_of_eq ?_)
  rw [mul_comm (ENNReal.ofReal (κ * _)), ← mul_assoc, ENNReal.inv_mul_cancel hd0 ENNReal.ofReal_ne_top, one_mul]

/-- **The limit away from 0.** -/
theorem lim_far {κ' : ℝ} {M' : ℝ → ℝ≥0∞} (h : Bd b κ M) (h' : Bd b κ' M') (hb : 0 < b) (hb1 : b < 1) (hκ : 0 ≤ κ) (hκ' : 0 ≤ κ') {s : ℝ}
    (hs : 0 < s) : Tendsto (fun n => ∫⁻ T in Ioi s, ex T * (avg (dn n) M T * avg (dn n) M' T)) atTop (𝓝 (∫⁻ T in Ioi s, ex T * (M T * M' T))) := by
  let c := ENNReal.ofReal (κ * (s / 2) ^ (b - 1)) * ENNReal.ofReal (κ' * (s / 2) ^ (b - 1))
  have hc : c < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hn : ∀ᶠ n in atTop, dn n ≤ s / 2 := dn_lim.eventually (ge_mem_nhds (by linarith))
  refine tendsto_lintegral_filter_of_dominated_convergence (fun T => ex T * c) (.of_forall fun n =>
    meas_ex.mul ((meas_avg _ h.meas).mul (meas_avg _ h'.meas))) (hn.mono fun n hn => ?_) ?_ ?_
  · refine (ae_restrict_mem measurableSet_Ioi).mono fun T hT => mul_le_mul_right ?_ _
    exact mul_le_mul' (h.avg_le hb1 hκ (dn_pos n) hn hT) (h'.avg_le hb1 hκ' (dn_pos n) hn hT)
  · rw [lintegral_mul_const _ meas_ex]
    refine (ENNReal.mul_lt_top ?_ hc).ne
    refine (lintegral_mono_set (Ioi_subset_Ioi hs.le)).trans_lt ?_
    rw [ex_int]; exact ENNReal.one_lt_top
  · refine ae_restrict_of_ae ?_
    filter_upwards [h.tendsto hb hκ, h'.tendsto hb hκ'] with T h1 h2
    exact ENNReal.Tendsto.const_mul (ENNReal.Tendsto.mul h1 (Or.inr (h'.lt_top T).ne) h2 (Or.inr (h.lt_top T).ne))
      (Or.inr ((ex_le T).trans_lt ENNReal.one_lt_top).ne)

/-- **The lower bound at 0** (Fatou). -/
theorem lim_near {κ' : ℝ} {M' : ℝ → ℝ≥0∞} (h : Bd b κ M) (h' : Bd b κ' M') (hb : 0 < b) (hκ : 0 ≤ κ) (hκ' : 0 ≤ κ') :
    ∫⁻ T in Ioi 0, ex T * (M T * M' T) ≤ liminf (fun n => ∫⁻ T in Ioi 0, ex T * (avg (dn n) M T * avg (dn n) M' T)) atTop := by
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (lintegral_liminf_le fun n => meas_ex.mul ((meas_avg _ h.meas).mul (meas_avg _ h'.meas)))
  refine ae_restrict_of_ae ?_
  filter_upwards [h.tendsto hb hκ, h'.tendsto hb hκ'] with T h1 h2
  exact (Tendsto.liminf_eq (ENNReal.Tendsto.const_mul (ENNReal.Tendsto.mul h1 (Or.inr (h'.lt_top T).ne) h2 (Or.inr (h.lt_top T).ne))
    (Or.inr ((ex_le T).trans_lt ENNReal.one_lt_top).ne))).symm

end CriticalFK.P286
