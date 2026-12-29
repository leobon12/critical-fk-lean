import CriticalFK.P433Loc
import CriticalFK.P433Side

/-! P433, part O: small moments, uniform near 2, of the length and the area of the tagged free field off the half-disk about its tag. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.For MoT.S03F1 MoT.Sk24t MoT.S24N9A MoT.S24BRB
open MoT.S24N15A (farW mem_far far_le)
open CriticalFK.P283 (hl)
open scoped ENNReal NNReal
namespace CriticalFK.P433

variable {η a : ℝ}

/-- The path of the comparison field. -/
def cpT (a : ℝ) (X : C(ℝ, ℝ)) : C(ℝ, ℝ) := ⟨fun s => X s - a * |s|, by fun_prop⟩

theorem far_split (R : HField → C(ℝ, ℝ)) (G : HField) :
    restrictField farW (tagFld η a 1 G 0) = restrictField farW (rd η (cpT a (R G)) (lat R G)) + regular farW (wfar η) := by
  have c1 : ContinuousOn (fun z : ℂ => cpT a (R G) (Real.log ‖z‖) - Q η * Real.log ‖z‖) (points hWin) :=
    (cont_path (cpT a (R G))).sub (continuousOn_const.mul (S24N15A.cont_lg le_rfl))
  have c0 := cont_path (R G)
  have cw : ContinuousOn (wfar η) (points farW) := cont_wfar.mono subset_union_left
  have ct := cont_tagMean η a 1
  have e0 : tagFld η a 1 G 0 = G + regular hWin (tagMean η a 1) := S11T.shift_zero _
  have e1 : G = lat R G + regular hWin (fun z => R G (Real.log ‖z‖)) := (rad_lat R G).symm
  rw [e0]
  conv_lhs => rw [e1]
  show _ = restrictField farW (lat R G + regular hWin fun z => cpT a (R G) (Real.log ‖z‖) - Q η * Real.log ‖z‖) + _
  rw [S03S2.rest_add far_le, S03S2.rest_add far_le, S03S2.rest_add far_le, S03S2.rest_reg far_le (S03S2.loc_cont c0),
    S03S2.rest_reg far_le (S03S2.loc_cont ct), S03S2.rest_reg far_le (S03S2.loc_cont c1), add_assoc, add_assoc,
    ← S03S2.reg_add (S03S2.loc_cont (c0.mono far_le)) (S03S2.loc_cont (ct.mono far_le)),
    ← S03S2.reg_add (S03S2.loc_cont (c1.mono far_le)) (S03S2.loc_cont cw)]
  refine congrArg _ (S03S2.reg_congr fun z _ => ?_)
  show R G _ + (_ - _ - _ + _ + _) = R G _ - a * |_| - _ + (-_ + _ + _)
  rw [max_eq_left zero_le_one]; ring

/-- The two sides of the comparison field. -/
theorem two_sides (hη : η ∈ Ioo (0 : ℝ) 2) {X : C(ℝ, ℝ)} {Y : HField} (H : LG η Y) :
    ln η (rd η (cpT a X) Y) univ ≤ ln η (rd η (cpI a (hp X)) Y) inR + ln η (rd η (cpT a (ps X)) Y) exR ∧
    ar η (rd η (cpT a X) Y) univ ≤ ar η (rd η (cpI a (hp X)) Y) inC + ar η (rd η (cpT a (ps X)) Y) exC := by
  have i1 : ∀ {s : ℝ}, s ≤ 0 → cpT a X s = cpI a (hp X) s := fun {s} hs => by
    show X s - a * |s| = √2 * ((√2)⁻¹ * X (-((-s).toNNReal : ℝ))) - a * ((-s).toNNReal : ℝ)
    rw [mul_inv_cancel_left₀ (Real.sqrt_ne_zero'.2 two_pos), Real.coe_toNNReal _ (by linarith), neg_neg, abs_of_nonpos hs]
  have i2 : ∀ {s : ℝ}, 0 ≤ s → cpT a X s = cpT a (ps X) s := fun {s} hs => by
    show X s - a * |s| = X (max s 0) - a * |s|
    rw [max_eq_left hs]
  have o : ∀ x, ENNReal.ofReal (Real.exp (x * 0)) = 1 := fun x => by simp
  constructor
  · refine (measure_mono (t := inR ∪ exR) fun x _ => le_total |x| 1).trans ((measure_union_le _ _).trans (add_le_add ?_ ?_))
    · have h := rd_len_le hη (cpT a X).continuous (cpI a (hp X)).continuous H (c := 0) meas_inR fun x hx => by
        rw [add_zero, i1 (Real.log_nonpos (abs_nonneg _) hx)]
      rwa [o, one_mul] at h
    · have h := rd_len_le hη (cpT a X).continuous (cpT a (ps X)).continuous H (c := 0) meas_exR fun x hx => by
        rw [add_zero, i2 (Real.log_nonneg hx)]
      rwa [o, one_mul] at h
  · refine (measure_mono (t := inC ∪ exC) fun x _ => le_total ‖x‖ 1).trans ((measure_union_le _ _).trans (add_le_add ?_ ?_))
    · have h := rd_area_le hη (cpT a X).continuous (cpI a (hp X)).continuous H (c := 0) meas_inC fun x hx => by
        rw [add_zero, i1 (Real.log_nonpos (norm_nonneg _) hx)]
      rwa [o, one_mul] at h
    · have h := rd_area_le hη (cpT a X).continuous (cpT a (ps X)).continuous H (c := 0) meas_exC fun x hx => by
        rw [add_zero, i2 (Real.log_nonneg hx)]
      rwa [o, one_mul] at h

theorem ps_law : (S03F3.radLaw 2).map ps = MoT.wiener.map up := by
  have h1 : MeasurePreserving (fun b : TwoSided => b.1) twoSided MoT.wiener :=
    (measurePreserving_fst (μ := MoT.wiener) (ν := MoT.wiener)).comp S03F3.twoSided_pair
  unfold S03F3.radLaw
  rw [Measure.map_map measurable_ps (S03F3.measurable_radPath 2), ← h1.map_eq, Measure.map_map measurable_up h1.measurable]
  exact congrArg (fun f => Measure.map f twoSided) (funext fun b => ps_rad b)

/-- Integrals over the outer path. -/
theorem ps_int {F : C(ℝ, ℝ) × HField → ℝ≥0∞} (mF : Measurable F) :
    ∫⁻ r : C(ℝ, ℝ) × HField, F (ps r.1, r.2) ∂(S03F3.radLaw 2).prod latL = ∫⁻ r : MoT.HalfPath × HField, F (up r.1, r.2) ∂MoT.wiener.prod latL := by
  have := rad_prob
  have m1 : MeasurePreserving ps (S03F3.radLaw 2) (MoT.wiener.map up) := ⟨measurable_ps, ps_law⟩
  have m2 : MeasurePreserving up MoT.wiener (MoT.wiener.map up) := ⟨measurable_up, rfl⟩
  have : IsProbabilityMeasure (MoT.wiener.map up) :=
    (Measure.isProbabilityMeasure_map_iff measurable_up.aemeasurable).2 inferInstance
  exact ((m1.prod (MeasurePreserving.id latL)).lintegral_comp mF).trans ((m2.prod (MeasurePreserving.id latL)).lintegral_comp mF).symm

theorem hp_int {F : MoT.HalfPath × HField → ℝ≥0∞} (mF : Measurable F) :
    ∫⁻ r : C(ℝ, ℝ) × HField, F (hp r.1, r.2) ∂(S03F3.radLaw 2).prod latL = ∫⁻ r : MoT.HalfPath × HField, F r ∂MoT.wiener.prod latL := by
  have := rad_prob
  have m1 : MeasurePreserving hp (S03F3.radLaw 2) MoT.wiener := ⟨measurable_hp, hp_law⟩
  exact (m1.prod (MeasurePreserving.id latL)).lintegral_comp mF

theorem measurable_cpT : Measurable (cpT a) := ContinuousMap.measurable_iff_eval.2 fun x => (ContinuousMap.measurable_eval x).sub_const _

theorem up_eq {w : MoT.HalfPath} (h0 : w 0 = 0) {s : ℝ} (hs : 0 ≤ s) : cpT a (up w) s = cpO a w s := by
  show √2 * (w s.toNNReal - w 0) - a * |s| = √2 * w s.toNNReal - a * (s.toNNReal : ℝ)
  rw [h0, sub_zero, abs_of_nonneg hs, Real.coe_toNNReal _ hs]

/-- One term. -/
theorem add_pow_le {x y : ℝ≥0∞} {q : ℝ} (hq : 0 ≤ q) (h1 : q ≤ 1) : (x + y) ^ q ≤ x ^ q + y ^ q := ENNReal.rpow_add_le_add_rpow _ _ hq h1

/-- **(E1)** Moments of the outer parts of the tagged field. -/
theorem out_mom (hη : η ∈ Ioo (0 : ℝ) 2) (ha : 0 < a) {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (hqa : q * η ≤ a / 2) :
    ∫⁻ G, ln η (tagFld η a 1 G 0) outR ^ q ∂freeH ≤
      ENNReal.ofReal (Real.exp 12) * (4 * ∫⁻ ω, ln η (hl a η ω) univ ^ q ∂twoSided.prod latL) ∧
    ∫⁻ G, ar η (tagFld η a 1 G 0) outC ^ q ∂freeH ≤
      ENNReal.ofReal (Real.exp 12) * (4 * ∫⁻ ω, ar η (hl a η ω) univ ^ q ∂twoSided.prod latL) := by
  obtain ⟨R, mR, hR⟩ := S03F3.radial_half
  have HR : IsR R := ⟨mR, hR⟩
  have H1 : IsGauss hWin kerS freeH (id : HField → HField) :=
    (isGauss_iff_law measurable_id.aemeasurable).2 (by rw [Measure.map_id]; exact gauss_freeH)
  have law := lat_law HR H1
  have mL : Measurable (lat R) := measurable_lat mR
  have m3 : Measurable fun G : HField => (R G, lat R G) := mR.prodMk mL
  have mp3 : MeasurePreserving (fun G : HField => (R G, lat R G)) freeH ((S03F3.radLaw 2).prod latL) := ⟨m3, law.2⟩
  have hw0 : ∀ᵐ r ∂MoT.wiener.prod latL, (r.1 : MoT.HalfPath) 0 = 0 := Measure.quasiMeasurePreserving_fst.ae S09C.ae_zero_wiener
  have hLG : ∀ᵐ r ∂MoT.wiener.prod latL, LG η r.2 := Measure.quasiMeasurePreserving_snd.ae (ae_LG hη)
  have hLG' : ∀ᵐ G ∂freeH, LG η (lat R G) := by
    have := rad_prob
    exact mp3.quasiMeasurePreserving.ae (p := fun r => LG η r.2) (Measure.quasiMeasurePreserving_snd.ae (ae_LG hη))
  obtain ⟨s1, s2, s3, s4⟩ := side_mom hη ha hq hqa
  have o : ∀ x, ENNReal.ofReal (Real.exp (x * 0)) = 1 := fun x => by simp
  have mfI : Measurable fun r : MoT.HalfPath × HField => rd η (cpI a r.1) r.2 := measurable_rd (measurable_cpI.comp measurable_fst) measurable_snd
  have mfT : Measurable fun r : C(ℝ, ℝ) × HField => rd η (cpT a r.1) r.2 := measurable_rd (measurable_cpT.comp measurable_fst) measurable_snd
  have mhp : Measurable fun r : C(ℝ, ℝ) × HField => (hp r.1, r.2) := (measurable_hp.comp measurable_fst).prodMk measurable_snd
  have mps : Measurable fun r : C(ℝ, ℝ) × HField => (ps r.1, r.2) := (measurable_ps.comp measurable_fst).prodMk measurable_snd
  have hc : ∀ {t : ℝ}, 0 ≤ t → t ≤ 12 → ENNReal.ofReal (Real.exp t) ^ q ≤ ENNReal.ofReal (Real.exp 12) := fun {t} h0 h12 => by
    rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by nlinarith))
  constructor
  · set S := ∫⁻ ω, ln η (hl a η ω) univ ^ q ∂twoSided.prod latL
    set f1 : MoT.HalfPath × HField → ℝ≥0∞ := fun r => ln η (rd η (cpI a r.1) r.2) inR ^ q with hf1
    set f2 : C(ℝ, ℝ) × HField → ℝ≥0∞ := fun r => ln η (rd η (cpT a r.1) r.2) exR ^ q with hf2
    have mf1 : Measurable f1 := ((measurable_ln meas_inR).comp mfI).pow_const q
    have mf2 : Measurable f2 := ((measurable_ln meas_exR).comp mfT).pow_const q
    have b2 : ∫⁻ r : MoT.HalfPath × HField, f2 (up r.1, r.2) ∂MoT.wiener.prod latL ≤ 2 * S := by
      refine (lintegral_mono_ae ?_).trans s2
      filter_upwards [hw0, hLG] with r h0 h1
      refine ENNReal.rpow_le_rpow ?_ hq.le
      have h := rd_len_le hη (cpT a (up r.1)).continuous (cpO a r.1).continuous h1 (c := 0) meas_exR fun x hx => by
        rw [add_zero, up_eq h0 (Real.log_nonneg hx)]
      rwa [o, one_mul] at h
    calc ∫⁻ G, ln η (tagFld η a 1 G 0) outR ^ q ∂freeH
        ≤ ∫⁻ G, ENNReal.ofReal (Real.exp 12) * (f1 (hp (R G), lat R G) + f2 (ps (R G), lat R G)) ∂freeH := by
          refine lintegral_mono_ae ?_
          filter_upwards [hLG', ae_Tg hη ha] with G h1 h2
          have h3 := (far_le_of hη (h2 0) (rd_edge hη (cpT a (R G)).continuous h1).1 (rd_area hη (cpT a (R G)).continuous h1).1 (far_split R G)).1
          refine (ENNReal.rpow_le_rpow (h3.trans (mul_le_mul_right (two_sides hη h1).1 _)) hq.le).trans ?_
          rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le]
          exact mul_le_mul' (hc (by norm_num) (by norm_num)) (add_pow_le hq.le hq1)
      _ = ENNReal.ofReal (Real.exp 12) * ∫⁻ r : C(ℝ, ℝ) × HField, (f1 (hp r.1, r.2) + f2 (ps r.1, r.2)) ∂(S03F3.radLaw 2).prod latL := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact congrArg _ (mp3.lintegral_comp ((mf1.comp mhp).add (mf2.comp mps)))
      _ ≤ _ := by
          have m4 : Measurable fun r : C(ℝ, ℝ) × HField => f1 (hp r.1, r.2) := mf1.comp mhp
          rw [lintegral_add_left m4, hp_int mf1, ps_int mf2, show (4 : ℝ≥0∞) = 2 + 2 by norm_num, add_mul]
          exact mul_le_mul' le_rfl (add_le_add s1 b2)
  · set S := ∫⁻ ω, ar η (hl a η ω) univ ^ q ∂twoSided.prod latL
    set f1 : MoT.HalfPath × HField → ℝ≥0∞ := fun r => ar η (rd η (cpI a r.1) r.2) inC ^ q with hf1
    set f2 : C(ℝ, ℝ) × HField → ℝ≥0∞ := fun r => ar η (rd η (cpT a r.1) r.2) exC ^ q with hf2
    have mf1 : Measurable f1 := ((measurable_ar meas_inC).comp mfI).pow_const q
    have mf2 : Measurable f2 := ((measurable_ar meas_exC).comp mfT).pow_const q
    have b2 : ∫⁻ r : MoT.HalfPath × HField, f2 (up r.1, r.2) ∂MoT.wiener.prod latL ≤ 2 * S := by
      refine (lintegral_mono_ae ?_).trans s4
      filter_upwards [hw0, hLG] with r h0 h1
      refine ENNReal.rpow_le_rpow ?_ hq.le
      have h := rd_area_le hη (cpT a (up r.1)).continuous (cpO a r.1).continuous h1 (c := 0) meas_exC fun x hx => by
        rw [add_zero, up_eq h0 (Real.log_nonneg hx)]
      rwa [o, one_mul] at h
    calc ∫⁻ G, ar η (tagFld η a 1 G 0) outC ^ q ∂freeH
        ≤ ∫⁻ G, ENNReal.ofReal (Real.exp 12) * (f1 (hp (R G), lat R G) + f2 (ps (R G), lat R G)) ∂freeH := by
          refine lintegral_mono_ae ?_
          filter_upwards [hLG', ae_Tg hη ha] with G h1 h2
          have h3 := (far_le_of hη (h2 0) (rd_edge hη (cpT a (R G)).continuous h1).1 (rd_area hη (cpT a (R G)).continuous h1).1 (far_split R G)).2
          refine (ENNReal.rpow_le_rpow (h3.trans (mul_le_mul_right (two_sides hη h1).2 _)) hq.le).trans ?_
          rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le]
          exact mul_le_mul' (hc (by norm_num) (by norm_num)) (add_pow_le hq.le hq1)
      _ = ENNReal.ofReal (Real.exp 12) * ∫⁻ r : C(ℝ, ℝ) × HField, (f1 (hp r.1, r.2) + f2 (ps r.1, r.2)) ∂(S03F3.radLaw 2).prod latL := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact congrArg _ (mp3.lintegral_comp ((mf1.comp mhp).add (mf2.comp mps)))
      _ ≤ _ := by
          have m4 : Measurable fun r : C(ℝ, ℝ) × HField => f1 (hp r.1, r.2) := mf1.comp mhp
          rw [lintegral_add_left m4, hp_int mf1, ps_int mf2, show (4 : ℝ≥0∞) = 2 + 2 by norm_num, add_mul]
          exact mul_le_mul' le_rfl (add_le_add s3 b2)

end CriticalFK.P433
