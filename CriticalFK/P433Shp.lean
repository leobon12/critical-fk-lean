import CriticalFK.P433Crit
import CriticalFK.P435LhsLim

/-! P433, part C2: the two sides of the statement as integrals over the shapes. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.For MoT.Sk24t MoT.S24BRB
open CriticalFK.S41 (len bank lenM pointAt moveStart medianRadius canon state D2 D3 sideLens noise beadLaw beadBy beadShape setLen)
open CriticalFK.P283 (hl)
open CriticalFK.P291 (Nice cr)
open CriticalFK.P432 (Fl cl)
open scoped ENNReal NNReal
namespace CriticalFK.P433

variable {h g : HField} {χ : ℝ × ℝ → ℝ≥0∞} {G : S04.DiskState → ℝ≥0∞}

/-! ## Measurable versions -/

/-- The integral over the marks, as a Borel function of the bead. -/
def JS (χ : ℝ × ℝ → ℝ≥0∞) (G : S04.DiskState → ℝ≥0∞) (h : HField) : ℝ≥0∞ :=
  ∫⁻ t, (Ioo 0 (sideLens 2 h).2).indicator (fun t => χ (t, (sideLens 2 h).2 - t) * G (P435.st0 (P435.cn (moveStart 2 .right t h)))) t

theorem mR : Measurable fun h : HField => (sideLens 2 h).2 := (P281.measurable_len 2 .right).ennreal_toReal

theorem mJS (hχ : Measurable χ) (hG : Measurable G) : Measurable (JS χ G) := by
  have m1 : Measurable fun p : HField × ℝ => (sideLens 2 p.1).2 := mR.comp measurable_fst
  have m2 : Measurable fun p : HField × ℝ => χ (p.2, (sideLens 2 p.1).2 - p.2) * G (P435.st0 (P435.cn (moveStart 2 .right p.2 p.1))) :=
    (hχ.comp (measurable_snd.prodMk (m1.sub measurable_snd))).mul
      (hG.comp (P435.measurable_st0.comp (P435.measurable_cn.comp (P430.measurable_moveStart .right))))
  have ms : MeasurableSet {p : HField × ℝ | 0 < p.2 ∧ p.2 < (sideLens 2 p.1).2} := (measurableSet_lt measurable_const measurable_snd).inter (measurableSet_lt measurable_snd m1)
  exact (m2.indicator ms).lintegral_prod_right'

theorem JS_eq (M : P435.Mv h) (hχ : Continuous χ) (hG : Continuous G) : JS χ G h = JJ χ G 2 h := by
  rw [← marks_JJ M hχ hG, JS, lintegral_indicator measurableSet_Ioo]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  rw [(M.move ht.1 ht.2).1.state]

/-! ## Constants added -/

theorem ln_two_shift (h : HField) (c : ℝ) : ln 2 (shift h c) = ENNReal.ofReal (Real.exp c) • ln 2 h := by
  have e : ∀ k : HField, ln 2 k = P291.unit • cr k := P291.lenM_two
  rw [e, e, P291.cr_shift, smul_comm]

theorem ar_two_shift (A : P47.CriticalGood h) (c : ℝ) : ar 2 (shift h c) = ENNReal.ofReal (Real.exp (2 * c)) • ar 2 h := by
  have A' : P47.CriticalGood (shift h c) := P47.criticalGood_add A (u := fun _ => c) continuousOn_const
  have e := P47.criticalChaos_eq (P47.sequenceLimit_add A.1 A.2.2 (u := fun _ => c) continuousOn_const)
  rw [withDensity_const] at e
  rw [ar_two A', ar_two A]
  exact e

theorem len_shift (h : HField) (c : ℝ) (s : Side) : len 2 s (shift h c) = ENNReal.ofReal (Real.exp c) * len 2 s h := by
  show ln 2 (shift h c) s.ray = _
  rw [ln_two_shift]; rfl

theorem fin_shift (c : ℝ) (hf : ∀ s, len 2 s h < ⊤) (s : Side) : len 2 s (shift h c) < ⊤ := by
  rw [len_shift]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hf s)

theorem af_shift (A : P435.Af h) (c : ℝ) : P435.Af (shift h c) :=
  ⟨P47.criticalGood_add A.good (u := fun _ => c) continuousOn_const, by
    rw [show S01.criticalChaos (shift h c) univ = _ from P291.chaos_shift A.good c]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top A.fin⟩

theorem mv_shift (M : P435.Mv h) (c : ℝ) : P435.Mv (shift h c) := ⟨M.fl.shift c, fin_shift c M.fin, af_shift M.area c⟩
theorem bd_shift (B : P435.Bd h) (c : ℝ) : P435.Bd (shift h c) := ⟨B.nice.shift c, fin_shift c B.fin, af_shift B.area c⟩

/-- **From the beads to the shapes.** -/
theorem shape_ae (W : ℝ) {p : HField → Prop} (hs : ∀ h, p h → ∀ c : ℝ, p (shift h c)) (H : ∀ᵐ h ∂beadLaw 2 W, p h) :
    ∀ᵐ ω ∂S04.stripNoiseLaw, p (hl (wedgeDrift 2 W) 2 ω) := by
  have h1 : ∀ᵐ q ∂noise.prod (S41.heightLaw (wedgeDrift 2 W)), p (beadOf 2 (wedgeDrift 2 W) 2 q) := ae_of_ae_map (S41.aemeasurable_beadOf 2 W) H
  have h2 : ∀ᵐ ω ∂noise, ∀ᵐ m ∂S41.heightLaw (wedgeDrift 2 W), p (beadOf 2 (wedgeDrift 2 W) 2 (ω, m)) := Measure.ae_ae_of_ae_prod h1
  have h3 : ∀ᵐ ω ∂noise, p (hl (wedgeDrift 2 W) 2 ω) := by
    filter_upwards [h2, P284.ae_bead_shift 2 W] with ω k1 k2
    have k3 : ∀ᵐ m : ℝ, p (beadOf 2 (wedgeDrift 2 W) 2 (ω, m)) := by
      unfold S41.heightLaw at k1
      rw [ae_withDensity_iff (by fun_prop)] at k1
      exact k1.mono fun m hm => hm (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
    obtain ⟨m, hm⟩ := k3.exists
    rw [k2 m, P283.beadShape_eq] at hm
    have := hs _ hm (-m)
    rwa [shift_shift, add_neg_cancel, S11T.shift_zero] at this
  exact h3

theorem drift3 : wedgeDrift 2 3 = 1 / 2 := by unfold wedgeDrift; norm_num

theorem ae_mv_shape : ∀ᵐ ω ∂S04.stripNoiseLaw, ∀ c : ℝ, P435.Mv (shift (hl (1 / 2) 2 ω) c) := by
  have := shape_ae 3 (p := P435.Mv) (fun h M c => mv_shift M c) P435.ae_mv
  rw [drift3] at this
  exact this.mono fun ω M c => mv_shift M c

theorem ae_bd_shape : ∀ᵐ ω ∂S04.stripNoiseLaw, ∀ c : ℝ, P435.Bd (shift (hl 0 2 ω) c) := by
  obtain ⟨S, -, h1, -, h2⟩ := P435.exists_bd
  have := shape_ae 2 (p := P435.Bd) (fun h M c => bd_shift M c) (h1.mono h2)
  rw [P430.drift_two] at this
  exact this.mono fun ω M c => bd_shift M c

/-! ## The left side -/

theorem lint_scale {l : ℝ} (h0 : 0 < l) (H : ℝ → ℝ≥0∞) : ∫⁻ f in Ioi (0 : ℝ), H f = ENNReal.ofReal l * ∫⁻ x in Ioi (0 : ℝ), H (l * x) := by
  have e := Real.smul_map_volume_mul_left h0.ne'
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
  conv_lhs => rw [← e]
  rw [lintegral_smul_measure, abs_of_pos h0, smul_eq_mul]
  congr 1
  refine ((Homeomorph.mulLeft₀ l h0.ne').measurableEmbedding.lintegral_map _).trans ?_
  refine lintegral_congr fun x => ?_
  show (Ioi (0 : ℝ)).indicator H (l * x) = (Ioi (0 : ℝ)).indicator (fun x => H (l * x)) x
  by_cases hx : 0 < x
  · rw [indicator_of_mem (show l * x ∈ Ioi (0 : ℝ) from mul_pos h0 hx), indicator_of_mem (show x ∈ Ioi (0 : ℝ) from hx)]
  · rw [indicator_of_notMem (show l * x ∉ Ioi (0 : ℝ) from fun k => hx ((mul_pos_iff_of_pos_left h0).1 k)), indicator_of_notMem (show x ∉ Ioi (0 : ℝ) from hx)]

/-- The integral over the shapes with the length `f` on the left. -/
def NN (χ : ℝ × ℝ → ℝ≥0∞) (G : S04.DiskState → ℝ≥0∞) (η a f : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, lf η (hl a η ω) ^ (2 * a / η) * JJ χ G η (shift (hl a η ω) (2 / η * Real.log (f / (lf η (hl a η ω)).toReal))) ∂twoSided.prod latL

theorem by_NN (hχ : Continuous χ) (hG : Continuous G) (f : ℝ) :
    ∫⁻ h, JS χ G h ∂beadBy 2 3 .left f = ENNReal.ofReal (f ^ (-(3 / 2) : ℝ)) * NN χ G 2 (1 / 2) f := by
  have m := mJS hχ.measurable (cont_meas hG)
  have hr : S41.rate 2 3 = 1 / 2 := by unfold S41.rate; rw [drift3]; norm_num
  rw [P435.lintegral_beadBy 3 .left f m, hr, show (2 / 2 * f ^ (-1 - 1 / 2 : ℝ) : ℝ) = f ^ (-(3 / 2) : ℝ) by norm_num]
  congr 1
  have mF : Measurable fun h => len 2 .left h ^ (1 / 2 : ℝ) * JS χ G (setLen 2 .left f h) := ((P281.measurable_len 2 .left).pow_const _).mul (m.comp (P435.measurable_setLen .left f))
  refine (lintegral_map' mF.aemeasurable (P281.aem_shape 2 3)).trans (lintegral_congr_ae ?_)
  have h1 : ∀ᵐ ω ∂noise, ∀ c : ℝ, P435.Mv (shift (hl (1 / 2) 2 ω) c) := ae_mv_shape
  refine h1.mono fun ω M => ?_
  simp only
  have e1 : beadShape 2 3 ω = hl (1 / 2) 2 ω := by rw [P283.beadShape_eq, drift3]
  have e2 : len 2 .left (hl (1 / 2) 2 ω) = lf 2 (hl (1 / 2) 2 ω) := by show lenM 2 _ Side.left.ray = _; rw [P435.left_ray]; rfl
  rw [e1]
  unfold setLen
  rw [JS_eq (M _) hχ hG, e2]
  norm_num

theorem TT_NN (φ : ℝ → ℝ) (η a l : ℝ) : TT φ χ G η a l = ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (φ x / (l * x)) * NN χ G η a (l * x) := rfl

/-- **The left side** of the statement. -/
theorem lhs_TT (hχ : Continuous χ) (hG : Continuous G) {φ : ℝ → ℝ} (h0 : ∀ x, 0 ≤ φ x) {l : ℝ} (hl0 : 0 < l) :
    ∫⁻ f in Ioi (0 : ℝ), ENNReal.ofReal (φ (f / l) * f ^ (1 / 2 : ℝ) * l⁻¹) * ∫⁻ h, JS χ G h ∂beadBy 2 3 .left f = TT φ χ G 2 (1 / 2) l := by
  simp only [by_NN hχ hG]
  rw [lint_scale hl0, TT_NN, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx : 0 < x := hx
  have hlx := mul_pos hl0 hx
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hl0.le, ← ENNReal.ofReal_mul (by have := h0 (l * x / l); positivity)]
  congr 2
  rw [mul_div_cancel_left₀ _ hl0.ne']
  have e : (l * x) ^ (1 / 2 : ℝ) * (l * x) ^ (-(3 / 2) : ℝ) = (l * x)⁻¹ := by rw [← Real.rpow_add hlx, ← Real.rpow_neg_one]; norm_num
  calc l * (φ x * (l * x) ^ (1 / 2 : ℝ) * l⁻¹) * (l * x) ^ (-(3 / 2) : ℝ) = φ x * ((l * x) ^ (1 / 2 : ℝ) * (l * x) ^ (-(3 / 2) : ℝ)) * (l * l⁻¹) := by ring
    _ = _ := by rw [e, mul_inv_cancel₀ hl0.ne', mul_one, div_eq_mul_inv]

/-! ## The right side -/

theorem ob_shape {ω : S04.StripNoise} {m : ℝ} (B0 : P435.Bd (hl 0 2 ω)) (B : P435.Bd (shift (hl 0 2 ω) m)) :
    Ob χ G m ω = χ (sideLens 2 (shift (hl 0 2 ω) m)) * G (state 2 (shift (hl 0 2 ω) m)) := by
  have f0 := fin_univ B0.nice B0.fin
  have a0 : ar 2 (hl 0 2 ω) univ < ⊤ := by rw [ar_two B0.area.good]; exact B0.area.fin
  have eL : Lm m ω = fv (ln 2 (shift (hl 0 2 ω) m)) := by unfold Lm; rw [ln_two_shift, fv_scale (Real.exp_pos _) f0]
  have eA : Am m ω = fv (ar 2 (shift (hl 0 2 ω) m)) := by unfold Am; rw [ar_two_shift B0.area.good, fv_scale (Real.exp_pos _) a0]
  unfold Ob
  rw [state_geo B, eL, eA, fv_coe (fin_univ B.nice B.fin)]
  have e1 : ∀ k : HField, sideLens 2 k = ((ln 2 k (Iio 0)).toReal, (ln 2 k (Ioi 0)).toReal) := fun k => by
    rw [← P435.left_ray, ← P435.right_ray]; rfl
  rw [e1]

/-- **The right side** of the statement. -/
theorem rhs_I2 (hχ : Measurable χ) (hG : Measurable G) : ∫⁻ h, χ (sideLens 2 h) * G (state 2 h) ∂D2 = I2 χ G := by
  obtain ⟨S, -, h1, -, h2⟩ := P435.exists_bd
  let F : HField → ℝ≥0∞ := fun h => χ (sideLens 2 h) * G (P435.st0 (P435.cn h))
  have mF : Measurable F := (hχ.comp ((P281.measurable_len 2 .left).ennreal_toReal.prodMk (P281.measurable_len 2 .right).ennreal_toReal)).mul
    (hG.comp (P435.measurable_st0.comp P435.measurable_cn))
  have e1 : ∫⁻ h, χ (sideLens 2 h) * G (state 2 h) ∂D2 = ∫⁻ h, F h ∂D2 := lintegral_congr_ae ((h1.mono h2).mono fun h B => by
    show _ = χ (sideLens 2 h) * G (P435.st0 (P435.cn h)); rw [← B.state])
  have hv : S41.heightLaw (wedgeDrift 2 2) = volume := by
    unfold S41.heightLaw; rw [P430.drift_two]
    simp only [neg_zero, zero_mul, Real.exp_zero, ENNReal.ofReal_one]
    exact withDensity_one
  have hb := S41.aemeasurable_beadOf 2 2
  rw [e1]
  show ∫⁻ h, F h ∂beadLaw 2 2 = _
  unfold beadLaw
  rw [lintegral_map' mF.aemeasurable hb]
  rw [hv] at hb ⊢
  rw [lintegral_prod_symm (fun q => F (beadOf 2 (wedgeDrift 2 2) 2 q)) (mF.comp_aemeasurable hb)]
  unfold I2
  refine lintegral_congr fun m => lintegral_congr_ae ?_
  have h3 : ∀ᵐ ω ∂noise, ∀ c : ℝ, P435.Bd (shift (hl 0 2 ω) c) := ae_bd_shape
  filter_upwards [h3, P284.ae_bead_shift 2 2] with ω B k
  have B0 : P435.Bd (hl 0 2 ω) := by have := B 0; rwa [S11T.shift_zero] at this
  rw [k m, P283.beadShape_eq, P430.drift_two, ob_shape B0 (B m), (B m).state]

end CriticalFK.P433
