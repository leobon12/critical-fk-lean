import CriticalFK.P433NN

/-! P433, part Po: windows, special tests, measurability in the length on the left, positivity. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.For MoT.Sk24t MoT.S24BRB
open CriticalFK.S41 (sideLens D2)
open CriticalFK.P283 (hl)
open scoped ENNReal NNReal
namespace CriticalFK.P433

variable {χ : ℝ × ℝ → ℝ≥0∞} {G : S04.DiskState → ℝ≥0∞} {B : ℝ≥0∞} {δ : ℝ}

/-! ## Windows -/

/-- A window which stays away from 0. -/
structure Wq (φ : ℝ → ℝ) : Prop where
  w : Wd φ
  off : ∃ r : ℝ, 0 < r ∧ ∀ x, x < r → φ x = 0

theorem Wq.fin {φ : ℝ → ℝ} (W : Wq φ) {l : ℝ} (hl0 : 0 < l) : ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (φ x / (l * x)) < ⊤ := by
  obtain ⟨r, hr, h⟩ := W.off
  have hi : Integrable fun x => φ x * (l * r)⁻¹ := (W.w.cont.integrable_of_hasCompactSupport W.w.cpt).mul_const _
  refine lt_of_le_of_lt ?_ hi.lintegral_lt_top
  refine (setLIntegral_mono' measurableSet_Ioi fun x hx => ENNReal.ofReal_le_ofReal ?_).trans (lintegral_mono' Measure.restrict_le_self le_rfl)
  have hx : 0 < x := hx
  rw [div_eq_mul_inv]
  rcases lt_or_ge x r with k | k
  · rw [h x k, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (inv_anti₀ (mul_pos hl0 hr) (mul_le_mul_of_nonneg_left k hl0.le)) (W.w.nn x)

/-- A cut-off. -/
def th (δ x : ℝ) : ℝ := max 0 (min 1 (min (x / δ - 1) (δ⁻¹ - x)))

theorem th_cont (δ : ℝ) : Continuous (th δ) := by unfold th; fun_prop
theorem th_nn (δ x : ℝ) : 0 ≤ th δ x := le_max_left _ _
theorem th_le (δ x : ℝ) : th δ x ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem th_supp {δ x : ℝ} (hd : 0 < δ) (h : th δ x ≠ 0) : x ∈ Icc δ δ⁻¹ := by
  by_contra hn
  refine h (max_eq_left ((min_le_right _ _).trans ?_))
  rcases not_and_or.1 hn with k | k
  · refine (min_le_left _ _).trans ?_
    rw [sub_nonpos, div_le_one hd]; exact (not_le.1 k).le
  · exact (min_le_right _ _).trans (by linarith [not_le.1 k])

theorem th_one {δ x : ℝ} (hd : 0 < δ) (h1 : 2 * δ ≤ x) (h2 : x + 1 ≤ δ⁻¹) : th δ x = 1 := by
  have : 1 ≤ x / δ - 1 := by rw [le_sub_iff_add_le, le_div_iff₀ hd]; linarith
  unfold th
  rw [min_eq_left (le_min this (by linarith))]; norm_num

/-- The scale of the `k`-th cut-off. -/
def dl (k : ℕ) : ℝ := (k + 2 : ℝ)⁻¹

theorem dl_pos (k : ℕ) : 0 < dl k := by unfold dl; positivity
theorem dl_le (k : ℕ) : dl k ≤ 1 := inv_le_one_of_one_le₀ (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith)

theorem th_ev {x : ℝ} (hx : 0 < x) : ∀ᶠ k : ℕ in atTop, th (dl k) x = 1 := by
  have h : Tendsto (fun k : ℕ => (k + 2 : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  filter_upwards [h.eventually_ge_atTop (2 / x), h.eventually_ge_atTop (x + 1)] with k h1 h2
  have h0 : (0 : ℝ) < k + 2 := by positivity
  refine th_one (dl_pos k) ?_ (by unfold dl; rwa [inv_inv])
  unfold dl
  rw [← div_eq_mul_inv, div_le_iff₀ h0]
  rw [div_le_iff₀ hx] at h1; linarith

/-- The special test of the lengths. -/
def ch (δ : ℝ) (p : ℝ × ℝ) : ℝ≥0∞ := ENNReal.ofReal (th δ p.1 * th δ p.2)

theorem ch_tq {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1) : Tq (ch δ) (fun _ => 1) 1 δ := by
  have k : ∀ p : ℝ × ℝ, ch δ p ≠ 0 → th δ p.1 ≠ 0 ∧ th δ p.2 ≠ 0 := fun p h =>
    ⟨fun e => h (by unfold ch; rw [e, zero_mul, ENNReal.ofReal_zero]), fun e => h (by unfold ch; rw [e, mul_zero, ENNReal.ofReal_zero])⟩
  refine ⟨⟨h0, h1, ENNReal.one_lt_top, fun p y => ?_, fun p y h => ?_⟩, ?_, continuous_const, fun p => ENNReal.ofReal_ne_top, fun _ => ENNReal.one_ne_top,
    fun p h => th_supp h0 (k p h).1, fun p h => th_supp h0 (k p h).2⟩
  · rw [mul_one]
    unfold ch
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (mul_le_one₀ (th_le _ _) (th_nn _ _) (th_le _ _))
  · rw [mul_one] at h; exact th_supp h0 (k p h).2
  · exact ENNReal.continuous_ofReal.comp (((th_cont δ).comp continuous_fst).mul ((th_cont δ).comp continuous_snd))

theorem ch_ev {p : ℝ × ℝ} (h1 : 0 < p.1) (h2 : 0 < p.2) : ∃ k : ℕ, ch (dl k) p = 1 := by
  obtain ⟨k, k1, k2⟩ := ((th_ev h1).and (th_ev h2)).exists
  exact ⟨k, by unfold ch; rw [k1, k2]; norm_num⟩

/-- The special window. -/
def ph0 : ℝ → ℝ := th (1 / 4)

theorem ph0_wq : Wq ph0 := by
  refine ⟨⟨th_cont _, ?_, th_nn _⟩, 1 / 4, by norm_num, fun x hx => ?_⟩
  · refine HasCompactSupport.intro (isCompact_Icc (a := (1 / 4 : ℝ)) (b := (1 / 4 : ℝ)⁻¹)) fun x hx => ?_
    by_contra h; exact hx (th_supp (by norm_num) h)
  · by_contra h; exact absurd (th_supp (by norm_num) h).1 (not_le.2 hx)

theorem ph0_one {x : ℝ} (h : x ∈ Icc (1 : ℝ) 2) : ph0 x = 1 := th_one (by norm_num) (by linarith [h.1]) (by norm_num; linarith [h.2])

/-! ## Measurability in the length -/

theorem meas_nf {J : HField → ℝ≥0∞} (hJ : Measurable J) (η a : ℝ) : Measurable fun q : ℝ × S04.StripNoise =>
    lf η (hl a η q.2) ^ (2 * a / η) * J (shift (hl a η q.2) (2 / η * Real.log (q.1 / (lf η (hl a η q.2)).toReal))) := by
  have m0 : Measurable fun q : ℝ × S04.StripNoise => hl a η q.2 := (P283.measurable_hl a η).comp measurable_snd
  have m1 : Measurable fun q : ℝ × S04.StripNoise => lf η (hl a η q.2) := measurable_lf.comp m0
  have m2 : Measurable fun q : ℝ × S04.StripNoise => shift (hl a η q.2) (2 / η * Real.log (q.1 / (lf η (hl a η q.2)).toReal)) :=
    S04C3.meas_shift m0 ((Real.measurable_log.comp (measurable_fst.div m1.ennreal_toReal)).const_mul _)
  exact (m1.pow_const _).mul (hJ.comp m2)

theorem mNN {η a : ℝ} (hη : η ∈ Ioo (0 : ℝ) 2) (ha : 0 < a) (hχ : Measurable χ) (hG : Measurable G) : Measurable (NN χ G η a) := by
  have m := (meas_nf (measurable_JB (η := η) hχ hG) η a).lintegral_prod_right' (ν := S04.stripNoiseLaw)
  have e : NN χ G η a = fun f => ∫⁻ ω, lf η (hl a η ω) ^ (2 * a / η) * JB χ G η (shift (hl a η ω) (2 / η * Real.log (f / (lf η (hl a η ω)).toReal))) ∂S04.stripNoiseLaw := by
    funext f
    refine lintegral_congr_ae ?_
    have h : ∀ᵐ ω ∂twoSided.prod latL, Fi η (hl a η ω) := ae_Fi_hl hη ha
    refine h.mono fun ω F => ?_
    simp only
    rw [JJ_eq hη (F.shift hη _)]
  rw [e]; exact m

theorem nn_JS (T : Tq χ G B δ) (f : ℝ) : ∀ᵐ ω ∂S04.stripNoiseLaw, lf 2 (hl (1 / 2) 2 ω) ^ (2 * (1 / 2) / 2 : ℝ) * JS χ G (shift (hl (1 / 2) 2 ω) (2 / 2 * Real.log (f / (lf 2 (hl (1 / 2) 2 ω)).toReal))) =
    Nf χ G 2 (1 / 2) f ω := ae_mv_shape.mono fun ω M => by unfold Nf; rw [JS_eq (M _) T.cχ T.cG]

theorem mNN2 (T : Tq χ G B δ) : Measurable (NN χ G 2 (1 / 2)) := by
  have m := (meas_nf (mJS T.cχ.measurable (cont_meas T.cG)) 2 (1 / 2)).lintegral_prod_right' (ν := S04.stripNoiseLaw)
  have e : NN χ G 2 (1 / 2) = fun f => ∫⁻ ω, lf 2 (hl (1 / 2) 2 ω) ^ (2 * (1 / 2) / 2 : ℝ) * JS χ G (shift (hl (1 / 2) 2 ω) (2 / 2 * Real.log (f / (lf 2 (hl (1 / 2) 2 ω)).toReal))) ∂S04.stripNoiseLaw := by
    funext f
    exact (lintegral_congr_ae (nn_JS T f)).symm
  rw [e]; exact m

/-! ## Positivity -/

theorem pos_I : ∃ k : ℕ, I2 (ch (dl k)) (fun _ => 1) ≠ 0 := by
  by_contra hn
  have hn : ∀ k : ℕ, I2 (ch (dl k)) (fun _ => 1) = 0 := fun k => by_contra fun h => hn ⟨k, h⟩
  have T := fun k => ch_tq (dl_pos k) (dl_le k)
  have m : ∀ k, Measurable fun h : HField => ch (dl k) (sideLens 2 h) := fun k =>
    (T k).cχ.measurable.comp ((P281.measurable_len 2 .left).ennreal_toReal.prodMk (P281.measurable_len 2 .right).ennreal_toReal)
  have h0 : ∀ᵐ h ∂D2, ∀ k, ch (dl k) (sideLens 2 h) = 0 := ae_all_iff.2 fun k => by
    have e := rhs_I2 (χ := ch (dl k)) (G := fun _ => 1) (T k).cχ.measurable measurable_const
    rw [hn k] at e
    simp only [mul_one] at e
    exact (lintegral_eq_zero_iff (m k)).1 e
  obtain ⟨S, -, h1, -, h2⟩ := P435.exists_bd
  have h3 : ∀ᵐ h ∂S41.beadLaw 2 2, (fun _ : HField => False) h := by
    have h4 : ∀ᵐ h ∂D2, False := by
      filter_upwards [h0, h1] with h k1 k2
      have B := h2 h k2
      have p : ∀ s, 0 < (S41.len 2 s h).toReal := fun s => ENNReal.toReal_pos (B.pos s).ne' (B.fin s).ne
      obtain ⟨k, hk⟩ := ch_ev (p := sideLens 2 h) (p .left) (p .right)
      rw [k1 k] at hk; exact zero_ne_one hk
    exact h4
  have hP : IsProbabilityMeasure S04.stripNoiseLaw := by unfold S04.stripNoiseLaw; infer_instance
  obtain ⟨ω, hω⟩ := (shape_ae 2 (p := fun _ => False) (fun _ h _ => h) h3).exists
  exact hω

theorem pos_T : ∃ k : ℕ, TT ph0 (ch (dl k)) (fun _ => 1) 2 (1 / 2) 1 ≠ 0 := by
  by_contra hn
  have hn : ∀ k : ℕ, TT ph0 (ch (dl k)) (fun _ => 1) 2 (1 / 2) 1 = 0 := fun k => by_contra fun h => hn ⟨k, h⟩
  have T := fun k => ch_tq (dl_pos k) (dl_le k)
  have hP : IsProbabilityMeasure S04.stripNoiseLaw := by unfold S04.stripNoiseLaw; infer_instance
  have h0 : ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))), ∀ k, ENNReal.ofReal (ph0 x / (1 * x)) * NN (ch (dl k)) (fun _ => 1) 2 (1 / 2) (1 * x) = 0 := ae_all_iff.2 fun k => by
    have m : Measurable fun x : ℝ => ENNReal.ofReal (ph0 x / (1 * x)) * NN (ch (dl k)) (fun _ => 1) 2 (1 / 2) (1 * x) :=
      (((th_cont _).measurable.div (measurable_id.const_mul 1)).ennreal_ofReal).mul ((mNN2 (T k)).comp (measurable_id.const_mul 1))
    exact (lintegral_eq_zero_iff m).1 (hn k)
  have h1 : ∀ᵐ x ∂(volume.restrict (Ioo (1 : ℝ) 2)), ∀ k, ENNReal.ofReal (ph0 x / (1 * x)) * NN (ch (dl k)) (fun _ => 1) 2 (1 / 2) (1 * x) = 0 :=
    ae_restrict_of_ae_restrict_of_subset (fun x hx => (zero_lt_one.trans hx.1 : (0 : ℝ) < x)) h0
  have hne : (ae (volume.restrict (Ioo (1 : ℝ) 2))).NeBot := by
    rw [ae_neBot, Ne, Measure.restrict_eq_zero, Real.volume_Ioo]; norm_num
  obtain ⟨x, hx, hx1⟩ := (h1.and (ae_restrict_mem measurableSet_Ioo)).exists
  have hx0 : 0 < x := zero_lt_one.trans hx1.1
  have h2 : ∀ k, NN (ch (dl k)) (fun _ => 1) 2 (1 / 2) (1 * x) = 0 := fun k => by
    refine (mul_eq_zero.1 (hx k)).resolve_left ?_
    rw [ph0_one ⟨hx1.1.le, hx1.2.le⟩]
    exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have h3 : ∀ᵐ ω ∂S04.stripNoiseLaw, ∀ k, Nf (ch (dl k)) (fun _ => 1) 2 (1 / 2) (1 * x) ω = 0 := ae_all_iff.2 fun k => by
    have m : Measurable fun ω => lf 2 (hl (1 / 2) 2 ω) ^ (2 * (1 / 2) / 2 : ℝ) * JS (ch (dl k)) (fun _ => 1) (shift (hl (1 / 2) 2 ω) (2 / 2 * Real.log ((1 * x) / (lf 2 (hl (1 / 2) 2 ω)).toReal))) :=
      Measurable.comp (g := fun q : ℝ × S04.StripNoise => lf 2 (hl (1 / 2) 2 q.2) ^ (2 * (1 / 2) / 2 : ℝ) * JS (ch (dl k)) (fun _ => 1) (shift (hl (1 / 2) 2 q.2) (2 / 2 * Real.log (q.1 / (lf 2 (hl (1 / 2) 2 q.2)).toReal))))
        (f := fun ω : S04.StripNoise => (1 * x, ω)) (meas_nf (mJS (T k).cχ.measurable measurable_const) 2 (1 / 2)) measurable_prodMk_left
    have e : ∫⁻ ω, Nf (ch (dl k)) (fun _ => 1) 2 (1 / 2) (1 * x) ω ∂S04.stripNoiseLaw = 0 := h2 k
    rw [← lintegral_congr_ae (nn_JS (T k) (1 * x))] at e
    have e2 := (lintegral_eq_zero_iff m).1 e
    filter_upwards [e2, nn_JS (T k) (1 * x)] with ω k1 k2
    rw [← k2]; exact k1
  obtain ⟨ω, h4, M⟩ := (h3.and ae_mv_shape).exists
  have M0 : P435.Mv (hl (1 / 2) 2 ω) := by have := M 0; rwa [S11T.shift_zero] at this
  set y := shift (hl (1 / 2) 2 ω) (2 / 2 * Real.log ((1 * x) / (lf 2 (hl (1 / 2) 2 ω)).toReal)) with hy
  have My : P435.Mv y := M _
  have fy := fin_univ My.fl.nice My.fin
  have dy : Dif (ln 2 y) := by have := dif_two My.fl fy; rwa [fv_coe fy] at this
  have f0 := fin_univ M0.fl.nice M0.fin
  have d0 : Dif (ln 2 (hl (1 / 2) 2 ω)) := by have := dif_two M0.fl f0; rwa [fv_coe f0] at this
  have l0 : lf 2 (hl (1 / 2) 2 ω) ≠ 0 := (d0.supp _ isOpen_Iio ⟨-1, by norm_num⟩).ne'
  have lt : lf 2 (hl (1 / 2) 2 ω) ≠ ⊤ := ((measure_mono (subset_univ _)).trans_lt f0).ne
  have h5 : ∀ k, JJ (ch (dl k)) (fun _ => 1) 2 y = 0 := fun k => by
    refine (mul_eq_zero.1 (h4 k)).resolve_left ?_
    exact fun e => by
      rcases ENNReal.rpow_eq_zero_iff.1 e with ⟨h, -⟩ | ⟨h, -⟩
      · exact l0 h
      · exact lt h
  have hR : 0 < Rt (ln 2 y) := ENNReal.toReal_pos (dy.supp _ isOpen_Ioi ⟨1, by norm_num⟩).ne' ((measure_mono (subset_univ _)).trans_lt fy).ne
  have h6 : ∀ᵐ b : ℝ, ∀ k, ch (dl k) (b, Rt (ln 2 y) - b) = 0 := ae_all_iff.2 fun k => by
    have e := jj_q (T k) two_ne_zero fy dy
    rw [h5 k] at e
    simp only [mul_one] at e
    exact (lintegral_eq_zero_iff ((T k).cχ.measurable.comp (measurable_id.prodMk (measurable_const.sub measurable_id)))).1 e.symm
  have hne2 : (ae (volume.restrict (Ioo (0 : ℝ) (Rt (ln 2 y))))).NeBot := by
    rw [ae_neBot, Ne, Measure.restrict_eq_zero, Real.volume_Ioo, sub_zero, ENNReal.ofReal_eq_zero, not_le]; exact hR
  have h7 : ∀ᵐ b ∂(volume.restrict (Ioo (0 : ℝ) (Rt (ln 2 y)))), (∀ k, ch (dl k) (b, Rt (ln 2 y) - b) = 0) ∧ b ∈ Ioo (0 : ℝ) (Rt (ln 2 y)) :=
    (ae_restrict_of_ae h6).and (ae_restrict_mem measurableSet_Ioo)
  obtain ⟨b, hb, hb1⟩ := h7.exists
  obtain ⟨k, hk⟩ := ch_ev (p := (b, Rt (ln 2 y) - b)) hb1.1 (sub_pos.2 hb1.2)
  rw [hb k] at hk; exact zero_ne_one hk

end CriticalFK.P433
