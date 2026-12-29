import CriticalFK.P435Lhs

/-! P435, second cut, part 16: the limit of the left-hand side of `Q7_R`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open MoT.S05M5 (Occ ob)
open CriticalFK.S41 (len bank viewFrom turnField viewLaw lineTouching sideLens viewInput viewCut D3 rate beadBy beadLaw)
open IGBlueprint.Lib.N5_3Fin (Good)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P435

theorem weight3 : S41.beadWeight 2 = 3 := by norm_num [S41.beadWeight]
theorem rate3 : rate 2 3 = 1 / 2 := by norm_num [rate, wedgeDrift]


/-- The mass of `D_3` with a prescribed length. -/
theorem mass3 (s : Side) : ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ l : ℝ, beadBy 2 3 s l univ = ENNReal.ofReal (l ^ (-(3 / 2) : ℝ)) * K := by
  refine ⟨∫⁻ h, len 2 s h ^ rate 2 3 ∂S41.noise.map (S41.beadShape 2 3), ?_, fun l => ?_⟩
  · have h3 := P280.Q3_lengths_of S41.beadWeight (Or.inr rfl) 2 P291.near_two s
    rw [weight3] at h3
    rw [lintegral_map' ((P281.measurable_len 2 s).pow_const _).aemeasurable (P281.aem_shape 2 3)]
    exact h3.2.2.1.ne
  · have h := lintegral_beadBy 3 s l (G := fun _ => 1) measurable_const
    simp only [lintegral_const, one_mul, mul_one] at h
    rw [h, rate3]; norm_num

theorem lens_eq3 (s : Side) {l : ℝ} (hl : 0 < l) : ∀ᵐ h ∂beadBy 2 3 s l, len 2 s h = ENNReal.ofReal l := by
  have h3 := P280.Q3_lengths_of S41.beadWeight (Or.inr rfl) 2 P291.near_two s
  rw [weight3] at h3
  exact (h3.2.2.2.2.1 l hl).2.2.2.mono fun _ h => h.1

theorem split3 (s : Side) {F : HField → ℝ≥0∞} (hF : Measurable F) : ∫⁻ h, F h ∂D3 = ∫⁻ l in Ioi 0, ∫⁻ h, F h ∂beadBy 2 3 s l := by
  have h3 := P280.Q3_lengths_of S41.beadWeight (Or.inr rfl) 2 P291.near_two s
  rw [weight3] at h3
  exact h3.2.2.2.2.2 F hF

theorem Win.big (w : Win) {x : ℝ} (h : x ∉ Icc w.lo w.hi) (hx : 0 < x) : w.fn (ENNReal.ofReal x) = 0 := by
  refine w.out _ fun h' => h ⟨(ENNReal.ofReal_le_ofReal_iff hx.le).1 h'.1, ?_⟩
  by_contra hn
  push Not at hn
  exact not_lt.2 h'.2 ((ENNReal.ofReal_lt_ofReal_iff hx).2 hn)

/-- The window on one length makes `D_3` finite. -/
theorem win_fin (w : Win) (s : Side) : ∫⁻ h, w.fn (len 2 s h) ∂D3 < ⊤ := by
  obtain ⟨K, hK, hm⟩ := mass3 s
  rw [split3 s (F := fun h => w.fn (len 2 s h)) (w.cont.measurable.comp (P281.measurable_len 2 s))]
  have h1 : ∀ l ∈ Ioi (0 : ℝ), ∫⁻ h, w.fn (len 2 s h) ∂beadBy 2 3 s l ≤
      (Icc w.lo w.hi).indicator (fun _ => w.sup * (ENNReal.ofReal (w.lo ^ (-(3 / 2) : ℝ)) * K)) l := fun l hl => by
    have hl : 0 < l := hl
    rw [lintegral_congr_ae ((lens_eq3 s hl).mono fun h e => congrArg w.fn e), lintegral_const, hm]
    by_cases h2 : l ∈ Icc w.lo w.hi
    · rw [indicator_of_mem h2]
      refine mul_le_mul' (w.le _) (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
      exact Real.rpow_le_rpow_of_nonpos w.lo_pos h2.1 (by norm_num)
    · rw [w.big h2 hl, zero_mul]; exact zero_le
  refine (setLIntegral_mono' measurableSet_Ioi h1).trans_lt ((setLIntegral_le_lintegral _ _).trans_lt ?_)
  rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.lt_top)) ENNReal.ofReal_lt_top

/-- **The test for `Q7_R`** at the scale `l`. -/
def FF (w₁ w w' : Win) (Ls : List Tst) (Rs : List (ℕ × Tst)) (l : ℝ) (z : ℝ × Chain (Bead 2) × Chain (Bead 2)) : ℝ≥0∞ :=
  w₁.fn (ENNReal.ofReal z.1) * (ol l ((tk z.2.1).toReal - z.1) * (lf w Ls z.2.1 * rt w' Rs z.2.2))

variable (w₁ w w' : Win) (Ls : List Tst) (Rs : List (ℕ × Tst))

theorem measurable_FF (l : ℝ) : Measurable (FF w₁ w w' Ls Rs l) := by
  refine (w₁.cont.measurable.comp measurable_fst.ennreal_ofReal).mul (((measurable_ol l).comp
    (((measurable_tk.comp measurable_snd.fst).ennreal_toReal).sub measurable_fst)).mul ?_)
  exact ((measurable_lf w Ls).comp measurable_snd.fst).mul ((measurable_rt w' Rs).comp measurable_snd.snd)

/-- The mean of the readings over the curve. -/
def Jz (h : HField) : ℝ≥0∞ :=
  ∫⁻ c, lf w Ls (S41.Cut.sides 2 (turnField 2 h, c)).1 * rt w' Rs (S41.Cut.sides 2 (turnField 2 h, c)).2 ∂lineTouching .right

theorem lhs_limit (hm : AEMeasurable (fun q => S41.Cut.sides 2 (viewCut q)) viewInput) {l : ℕ → ℝ} (hl : ∀ n, 0 < l n) (h0 : Tendsto l atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ q, FF w₁ w w' Ls Rs (l n) ((sideLens 2 q.1.1).2, S41.Cut.sides 2 (viewCut q)) ∂viewInput) atTop
      (𝓝 (∫⁻ h, w₁.fn (len 2 .right h) * (Io * Jz w w' Ls Rs h) ∂D3)) := by
  have pr : IsProbabilityMeasure viewLaw := P431.prob_view
  have prl : IsProbabilityMeasure (lineTouching .right) := prob_line .right
  set C := pb w Ls.length * pb w' Rs.length with hC
  have hCt : C ≠ ⊤ := ENNReal.mul_ne_top (pb_ne _ _) (pb_ne _ _)
  have mL : ∀ s, Measurable fun h => (len 2 s h).toReal := fun s => (P281.measurable_len 2 s).ennreal_toReal
  let T : Set (HField × ℝ) := {p | 0 < p.2 ∧ p.2 < (sideLens 2 p.1).1}
  have mT : MeasurableSet T := (measurableSet_lt measurable_const measurable_snd).inter (measurableSet_lt measurable_snd ((mL .left).comp measurable_fst))
  let f : ℕ → (HField × ℝ) × Curve → ℝ≥0∞ := fun n q => FF w₁ w w' Ls Rs (l n) ((sideLens 2 q.1.1).2, S41.Cut.sides 2 (viewCut q))
  have hf : ∀ n, AEMeasurable (f n) viewInput := fun n =>
    (measurable_FF w₁ w w' Ls Rs (l n)).comp_aemeasurable (((mL .right).comp measurable_fst.fst).aemeasurable.prodMk hm)
  let g : ℕ → HField × ℝ → ℝ≥0∞ := fun n p => ∫⁻ c, f n (p, c) ∂viewLaw
  have hg : ∀ n, AEMeasurable (T.indicator (g n)) (D3.prod volume) := fun n => (aemeasurable_indicator_iff mT).2 (hf n).lintegral_prod_right'
  have e1 : ∀ n, ∫⁻ q, f n q ∂viewInput = ∫⁻ h, (∫⁻ b, T.indicator (g n) (h, b)) ∂D3 := fun n => by
    unfold viewInput
    rw [lintegral_prod _ (hf n), ← lintegral_prod _ (hg n), lintegral_indicator mT]
  let J : HField → ℝ → ℝ≥0∞ := fun h b =>
    ∫⁻ c, lf w Ls (S41.Cut.sides 2 (viewFrom 2 b h, c)).1 * rt w' Rs (S41.Cut.sides 2 (viewFrom 2 b h, c)).2 ∂viewLaw
  have hJ : ∀ h b, J h b ≤ C := fun h b => by
    refine (lintegral_mono fun c => mul_le_mul' (lf_le w Ls _) (rt_le w' Rs _)).trans ?_
    rw [lintegral_const, measure_univ, mul_one]
  have e2 : ∀ h, Gd h → ∀ n, ∫⁻ b, T.indicator (g n) (h, b) = w₁.fn (len 2 .right h) * ∫⁻ b in Ioo 0 (len 2 .left h).toReal, ol (l n) b * J h b := by
    intro h G n
    have hw : w₁.fn (len 2 .right h) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top (w₁.le _)
    rw [← lintegral_const_mul' _ _ hw, ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun b => ?_
    by_cases hb : b ∈ Ioo 0 (len 2 .left h).toReal
    · rw [indicator_of_mem (show (h, b) ∈ T from hb), indicator_of_mem hb]
      have ho : ol (l n) b ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
      show ∫⁻ c, f n ((h, b), c) ∂viewLaw = _
      rw [← lintegral_const_mul' _ _ ho, ← lintegral_const_mul' _ _ hw]
      refine lintegral_congr_ae ((tk_view G hb).mono fun c hc => ?_)
      show w₁.fn (ENNReal.ofReal (len 2 .right h).toReal) * (ol (l n) ((tk (S41.Cut.sides 2 (viewFrom 2 b h, c)).1).toReal - (len 2 .right h).toReal) * _) = _
      rw [hc, ENNReal.toReal_add ENNReal.ofReal_ne_top (G.fin _).ne, ENNReal.toReal_ofReal hb.1.le, add_sub_cancel_right, ENNReal.ofReal_toReal (G.fin _).ne]
      rfl
    · rw [indicator_of_notMem (show (h, b) ∉ T from hb), indicator_of_notMem hb]
  show Tendsto (fun n => ∫⁻ q, f n q ∂viewInput) atTop _
  rw [funext e1]
  refine tendsto_lintegral_of_dominated_convergence' (fun h => w₁.fn (len 2 .right h) * (Io * C)) (fun n => (hg n).lintegral_prod_right') (fun n => ?_) ?_ ?_
  · filter_upwards [ae_gd] with h G
    rw [e2 h G n]
    refine mul_le_mul_right ?_ _
    calc ∫⁻ b in Ioo 0 (len 2 .left h).toReal, ol (l n) b * J h b ≤ ∫⁻ b, ol (l n) b * C :=
          (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun b => mul_le_mul_right (hJ h b) _)
      _ = Io * C := by rw [lintegral_mul_const _ (measurable_ol _), ol_int (hl n)]
  · rw [lintegral_mul_const' _ _ (ENNReal.mul_ne_top Io_ne hCt)]
    exact (ENNReal.mul_lt_top (win_fin w₁ .right) (ENNReal.mul_lt_top Io_ne.lt_top hCt.lt_top)).ne
  · filter_upwards [ae_gd] with h G
    rw [funext fun n => e2 h G n]
    have hz : Jz w w' Ls Rs h ≠ ⊤ := by
      refine ne_top_of_le_ne_top hCt ((lintegral_mono fun c => mul_le_mul' (lf_le w Ls _) (rt_le w' Rs _)).trans ?_)
      rw [lintegral_const, measure_univ, mul_one]
    exact ENNReal.Tendsto.const_mul (avg_tendsto hz (view_tendsto G w w' Ls Rs) (ENNReal.toReal_pos (G.pos _).ne' (G.fin _).ne) hl h0)
      (Or.inr (ne_top_of_le_ne_top ENNReal.coe_ne_top (w₁.le _)))

/-- **The limit, read in the cut of `Q9_first`.** -/
theorem lhs_value : ∫⁻ h, w₁.fn (len 2 .right h) * (Io * Jz w w' Ls Rs h) ∂D3 =
    Io * ∫⁻ p, w₁.fn (bb .left (0, one) (S41.Cut.sides 2 p).1) * (lf w Ls (S41.Cut.sides 2 p).1 * rt w' Rs (S41.Cut.sides 2 p).2) ∂D3.prod (lineTouching .right) := by
  obtain ⟨S, mS, hS⟩ := P432.exists_sd
  have prl : IsProbabilityMeasure (lineTouching .right) := prob_line .right
  let Φ : Chain (Bead 2) × Chain (Bead 2) → ℝ≥0∞ := fun x => lf w Ls x.1 * rt w' Rs x.2
  have mΦ : Measurable Φ := ((measurable_lf w Ls).comp measurable_fst).mul ((measurable_rt w' Rs).comp measurable_snd)
  have hgood : ∀ᵐ c ∂lineTouching .right, Good c := P434.ae_lineOk.mono fun c hc => hc.good
  let Z : HField × Curve → ℝ≥0∞ := fun p => w₁.fn (len 2 .left p.1) * Φ (S p)
  have mZ : Measurable Z := (w₁.cont.measurable.comp ((P281.measurable_len 2 .left).comp measurable_fst)).mul (mΦ.comp mS)
  have mZ' : Measurable fun k => ∫⁻ c, Z (k, c) ∂lineTouching .right := mZ.lintegral_prod_right'
  have mt := P281.meas_turn 2
  have hw : ∀ x, w₁.fn x ≠ ⊤ := fun x => ne_top_of_le_ne_top ENNReal.coe_ne_top (w₁.le _)
  have e1 : ∫⁻ h, w₁.fn (len 2 .right h) * (Io * Jz w w' Ls Rs h) ∂D3 = Io * ∫⁻ h, (∫⁻ c, Z (turnField 2 h, c) ∂lineTouching .right) ∂D3 := by
    rw [← lintegral_const_mul' _ _ Io_ne]
    refine lintegral_congr_ae (ae_gd.mono fun h G => ?_)
    simp only []
    rw [mul_left_comm]; congr 1
    unfold Jz
    rw [← lintegral_const_mul' _ _ (hw _)]
    refine lintegral_congr_ae (hgood.mono fun c hc => ?_)
    show _ = w₁.fn (len 2 .left (turnField 2 h)) * Φ (S (turnField 2 h, c))
    rw [G.swap, hS _ _ hc]; rfl
  have hz : ∀ᵐ k ∂D3, Ry .left k ∧ el .left k = bank 2 k .left := by
    filter_upwards [P291.nice_bead 3, P434.len_three] with k a1 a2 using ry_of_nice a1 (a2 _)
  rw [e1, ← lintegral_map mZ' mt, D3_turn]
  congr 1
  -- measurable version of the reading
  let Z' : HField × Curve → ℝ≥0∞ := fun p => w₁.fn (bb .left (0, one) (S p).1) * Φ (S p)
  have mZ1 : Measurable Z' := (w₁.cont.measurable.comp ((measurable_bb .left _).comp (measurable_fst.comp mS))).mul (mΦ.comp mS)
  have e2 : ∫⁻ p, w₁.fn (bb .left (0, one) (S41.Cut.sides 2 p).1) * (lf w Ls (S41.Cut.sides 2 p).1 * rt w' Rs (S41.Cut.sides 2 p).2) ∂D3.prod (lineTouching .right) =
      ∫⁻ p, Z' p ∂D3.prod (lineTouching .right) := by
    refine lintegral_congr_ae ((Measure.quasiMeasurePreserving_snd (μ := D3)).ae hgood |>.mono fun p hp => ?_)
    show _ = w₁.fn (bb .left (0, one) (S (p.1, p.2)).1) * Φ (S (p.1, p.2))
    rw [hS _ _ hp]
  rw [e2, lintegral_prod _ mZ1.aemeasurable]
  refine lintegral_congr_ae (hz.mono fun k ⟨a1, a2⟩ => lintegral_congr_ae ?_)
  have hm := P291.line_miss (l := 0) (r := -1) (by norm_num) (by norm_num)
  filter_upwards [P434.ae_lineOk, miss_real (ν := lineTouching .right) hm.2 .left (el .left k) (el_pos _ _)] with c b1 b2
  show w₁.fn (len 2 .left k) * Φ (S (k, c)) = w₁.fn (bb .left (0, one) (S (k, c)).1) * Φ (S (k, c))
  congr 2
  obtain ⟨d, hd⟩ := P289.exists_isCut b1.good 2 k
  obtain ⟨c1, c2, -⟩ := lst_run (P291.lst b1.good b1.geom.null (hd .left)) a1 b2
  rw [hS _ _ b1.good]
  show _ = bb .left (0, one) (S41.Cut.side 2 .left (k, c))
  rw [P291.side_eq (p := (k, c)) b1.good hd .left, bb_total .left c1.ray, c2, P291.len_bank, ← a2]; rfl

end CriticalFK.P435
