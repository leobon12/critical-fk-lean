import CriticalFK.P433Const

/-! P433, part Re: the statement `Q8_Z` with real integrals and signs. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.For MoT.Sk24t MoT.S24BRB
open CriticalFK.S41 (len moveStart state D2 D3 sideLens noise beadLaw beadBy beadShape setLen quadrant Window1)
open CriticalFK.P283 (hl)
open scoped ENNReal NNReal
namespace CriticalFK.P433

/-- Linear combinations of integrals of nonnegative functions. -/
theorem lin {X ι : Type*} [MeasurableSpace X] [Fintype ι] {μ : Measure X} (s : ι → ℝ) (F : ι → X → ℝ≥0∞) (mF : ∀ i, AEMeasurable (F i) μ)
    (fin : ∀ i, ∫⁻ x, F i x ∂μ ≠ ⊤) {u : X → ℝ} (hu : ∀ᵐ x ∂μ, u x = ∑ i, s i * (F i x).toReal) : ∫ x, u x ∂μ = ∑ i, s i * (∫⁻ x, F i x ∂μ).toReal := by
  rw [integral_congr_ae hu, integral_finset_sum _ fun i _ => (integrable_toReal_of_lintegral_ne_top (mF i) (fin i)).const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, integral_toReal (mF i) (ae_lt_top' (mF i) (fin i))]

/-! ## Signs -/

/-- The sign and the parts. -/
def sg (b : Bool) : ℝ := if b then 1 else -1
def pt' (b : Bool) (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (sg b * x)

theorem pt_sum (x : ℝ) : ∑ b, sg b * (pt' b x).toReal = x := by
  unfold pt' sg
  rw [Fintype.sum_bool, if_pos rfl, if_neg (by decide), one_mul, one_mul, neg_one_mul, neg_one_mul, ENNReal.toReal_ofReal', ENNReal.toReal_ofReal']
  rcases le_total 0 x with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring

theorem pt_cont (b : Bool) : Continuous (pt' b) := by unfold pt'; exact ENNReal.continuous_ofReal.comp (continuous_const.mul continuous_id)
theorem pt_le (b : Bool) {x C : ℝ} (h : |x| ≤ C) : pt' b x ≤ ENNReal.ofReal C := by
  refine ENNReal.ofReal_le_ofReal ?_
  unfold sg
  split_ifs
  · rw [one_mul]; exact (le_abs_self x).trans h
  · rw [neg_one_mul]; exact (neg_le_abs x).trans h
theorem pt_zero (b : Bool) : pt' b 0 = 0 := by simp [pt']

theorem two_sum (x y : ℝ) : ∑ i : Bool × Bool, sg i.1 * sg i.2 * (pt' i.1 x * pt' i.2 y).toReal = x * y := by
  conv_rhs => rw [← pt_sum x, ← pt_sum y, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ENNReal.toReal_mul]; ring

/-! ## The tests -/

theorem supp_box {χ : ℝ × ℝ → ℝ} (hs : HasCompactSupport χ) (hq : tsupport χ ⊆ quadrant) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ p, χ p ≠ 0 → p.1 ∈ Icc δ δ⁻¹ ∧ p.2 ∈ Icc δ δ⁻¹ := by
  rcases (tsupport χ).eq_empty_or_nonempty with he | hn
  · exact ⟨1, one_pos, le_rfl, fun p hp => absurd (subset_tsupport χ hp) (by rw [he]; exact notMem_empty p)⟩
  obtain ⟨p₀, h0, h1⟩ := IsCompact.exists_isMinOn hs hn (f := fun p : ℝ × ℝ => min (min p.1 p.2) (min (1 + |p.1|)⁻¹ (1 + |p.2|)⁻¹))
    (Continuous.continuousOn (by
      have a : ∀ x : ℝ, 1 + |x| ≠ 0 := fun x => by positivity
      exact (continuous_fst.min continuous_snd).min (((continuous_const.add continuous_fst.abs).inv₀ fun p => a _).min ((continuous_const.add continuous_snd.abs).inv₀ fun p => a _))))
  have hp := hq h0
  set m := min (min p₀.1 p₀.2) (min (1 + |p₀.1|)⁻¹ (1 + |p₀.2|)⁻¹) with hm
  have m0 : 0 < m := lt_min (lt_min hp.1 hp.2) (lt_min (by positivity) (by positivity))
  refine ⟨m, m0, ?_, fun p hpp => ?_⟩
  · refine (min_le_right _ _).trans ((min_le_left _ _).trans (inv_le_one_of_one_le₀ ?_))
    linarith [abs_nonneg p₀.1]
  · have h2 : m ≤ min (min p.1 p.2) (min (1 + |p.1|)⁻¹ (1 + |p.2|)⁻¹) := h1 (subset_tsupport χ hpp)
    have a1 := h2.trans ((min_le_left _ _).trans (min_le_left _ _))
    have a2 := h2.trans ((min_le_left _ _).trans (min_le_right _ _))
    have a3 := h2.trans ((min_le_right _ _).trans (min_le_left _ _))
    have a4 := h2.trans ((min_le_right _ _).trans (min_le_right _ _))
    have up : ∀ x : ℝ, m ≤ (1 + |x|)⁻¹ → x ≤ m⁻¹ := fun x h => by
      have := (le_inv_comm₀ m0 (by positivity)).1 h
      linarith [le_abs_self x]
    exact ⟨⟨a1, up _ a3⟩, a2, up _ a4⟩

theorem parts_tq {χ : ℝ × ℝ → ℝ} {G : S04.DiskState → ℝ} (cχ : Continuous χ) (hs : HasCompactSupport χ) (hq : tsupport χ ⊆ quadrant) (cG : Continuous G)
    (bG : ∃ C, ∀ x, |G x| ≤ C) : ∃ (B : ℝ≥0∞) (δ : ℝ), ∀ i : Bool × Bool, Tq (fun p => pt' i.1 (χ p)) (fun y => pt' i.2 (G y)) B δ := by
  obtain ⟨δ, d0, d1, hd⟩ := supp_box hs hq
  obtain ⟨C, hC⟩ := bG
  obtain ⟨C', hC'⟩ := hs.exists_bound_of_continuous cχ
  refine ⟨ENNReal.ofReal C' * ENNReal.ofReal C, δ, fun i => ?_⟩
  have k : ∀ p, pt' i.1 (χ p) ≠ 0 → χ p ≠ 0 := fun p h e => h (by rw [e, pt_zero])
  exact ⟨⟨d0, d1, ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top, fun p y => mul_le_mul' (pt_le _ (hC' p)) (pt_le _ (hC y)),
      fun p y h => (hd p (k p (left_ne_zero_of_mul h))).2⟩, (pt_cont _).comp cχ, (pt_cont _).comp cG, fun _ => ENNReal.ofReal_ne_top, fun _ => ENNReal.ofReal_ne_top,
    fun p h => (hd p (k p h)).1, fun p h => (hd p (k p h)).2⟩

theorem win_wq (φ : Window1) : Wq φ.fn := by
  refine ⟨⟨φ.cont, φ.compact, φ.nonneg⟩, ?_⟩
  rcases (tsupport φ.fn).eq_empty_or_nonempty with he | hn
  · refine ⟨1, one_pos, fun x _ => ?_⟩
    by_contra h; have := subset_tsupport φ.fn h; rw [he] at this; exact this
  · obtain ⟨r, hr, h⟩ := IsCompact.exists_isLeast φ.compact hn
    refine ⟨r, φ.inside hr, fun x hx => ?_⟩
    by_contra h1; exact absurd (h (subset_tsupport φ.fn h1)) (not_le.2 hx)

theorem win_int (φ : Window1) : (Iw φ.fn).toReal = ∫ x, φ.fn x := by
  have h0 : ∀ x ∉ Ioi (0 : ℝ), φ.fn x = 0 := fun x hx => by by_contra h; exact hx (φ.inside (subset_tsupport φ.fn h))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0]
  unfold Iw
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ φ.nonneg) φ.cont.aestronglyMeasurable]

/-! ## The three levels -/

/-- Almost all beads with a prescribed length are good. -/
theorem ae_by (f : ℝ) : ∀ᵐ h ∂beadBy 2 3 .left f, P435.Mv h := by
  unfold beadBy
  refine Measure.ae_smul_measure ?_ _
  have : StandardBorelSpace HField := S15O3.stdFld hWin
  have a' : AEMeasurable (fun ω => setLen 2 .left f (beadShape 2 3 ω)) (noise.withDensity fun ω => len 2 .left (beadShape 2 3 ω) ^ S41.rate 2 3) :=
    ((P435.measurable_setLen .left f).comp_aemeasurable (P281.aem_shape 2 3)).mono_ac (withDensity_absolutelyContinuous _ _)
  refine S15O3.ae_map_law a' ?_
  refine (withDensity_absolutelyContinuous _ _).ae_le ?_
  have h1 : ∀ᵐ ω ∂noise, ∀ c : ℝ, P435.Mv (shift (hl (1 / 2) 2 ω) c) := ae_mv_shape
  refine h1.mono fun ω M => ?_
  have e1 : beadShape 2 3 ω = hl (1 / 2) 2 ω := by rw [P283.beadShape_eq, drift3]
  rw [e1]
  exact M _

variable {χ : ℝ × ℝ → ℝ} {G : S04.DiskState → ℝ} {B : ℝ≥0∞} {δ : ℝ}

/-- The parts of the tests. -/
abbrev χp (χ : ℝ × ℝ → ℝ) (i : Bool × Bool) (p : ℝ × ℝ) : ℝ≥0∞ := pt' i.1 (χ p)
abbrev Gp (G : S04.DiskState → ℝ) (i : Bool × Bool) (y : S04.DiskState) : ℝ≥0∞ := pt' i.2 (G y)
abbrev ss (i : Bool × Bool) : ℝ := sg i.1 * sg i.2

theorem js_le (T : ∀ i, Tq (χp χ i) (Gp G i) B δ) (i : Bool × Bool) {h : HField} (M : P435.Mv h) :
    JS (χp χ i) (Gp G i) h ≤ ∫⁻ b, (Icc δ δ⁻¹).indicator (fun _ => B) b := by
  have f := fin_univ M.fl.nice M.fin
  have d : Dif (ln 2 h) := by have := dif_two M.fl f; rwa [fv_coe f] at this
  rw [JS_eq M (T i).cχ (T i).cG]; exact jj_le (T i) two_ne_zero f d

theorem lev1 (T : ∀ i, Tq (χp χ i) (Gp G i) B δ) {h : HField} (M : P435.Mv h) :
    ∫ t in Ioo 0 (sideLens 2 h).2, χ (t, (sideLens 2 h).2 - t) * G (state 2 (moveStart 2 .right t h)) = ∑ i, ss i * (JS (χp χ i) (Gp G i) h).toReal := by
  have mm : Measurable fun t : ℝ => P435.st0 (P435.cn (moveStart 2 .right t h)) := P435.measurable_st0.comp (P435.measurable_cn.comp
    (Measurable.comp (g := fun p : HField × ℝ => moveStart 2 .right p.2 p.1) (f := fun t : ℝ => (h, t)) (P430.measurable_moveStart .right) measurable_prodMk_left))
  have e : ∀ i, JS (χp χ i) (Gp G i) h = ∫⁻ t in Ioo 0 (sideLens 2 h).2, χp χ i (t, (sideLens 2 h).2 - t) * Gp G i (P435.st0 (P435.cn (moveStart 2 .right t h))) :=
    fun i => lintegral_indicator measurableSet_Ioo _
  simp only [e]
  refine lin _ _ (fun i => ?_) (fun i => ?_) ?_
  · exact (((T i).cχ.measurable.comp (measurable_id.prodMk (measurable_const.sub measurable_id))).mul ((cont_meas (T i).cG).comp mm)).aemeasurable
  · rw [← e]; exact ((js_le T i M).trans_lt (dom_fin (T i))).ne
  · refine (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun t ht => ?_)
    rw [(M.move ht.1 ht.2).1.state]
    exact (two_sum _ _).symm

theorem by_fin {f : ℝ} : beadBy 2 3 .left f univ < ⊤ := by
  obtain ⟨K, hK, h⟩ := P435.mass3 .left
  rw [h]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.lt_top

theorem lev2_fin (T : ∀ i, Tq (χp χ i) (Gp G i) B δ) (f : ℝ) (i : Bool × Bool) : ∫⁻ h, JS (χp χ i) (Gp G i) h ∂beadBy 2 3 .left f ≠ ⊤ := by
  refine ((lintegral_mono_ae ((ae_by f).mono fun h M => js_le T i M)).trans_lt ?_).ne
  rw [lintegral_const]; exact ENNReal.mul_lt_top (dom_fin (T i)) by_fin

theorem lev2 (T : ∀ i, Tq (χp χ i) (Gp G i) B δ) (f : ℝ) :
    ∫ h, (∫ t in Ioo 0 (sideLens 2 h).2, χ (t, (sideLens 2 h).2 - t) * G (state 2 (moveStart 2 .right t h))) ∂beadBy 2 3 .left f =
      ∑ i, ss i * (∫⁻ h, JS (χp χ i) (Gp G i) h ∂beadBy 2 3 .left f).toReal :=
  lin _ _ (fun i => (mJS (T i).cχ.measurable (cont_meas (T i).cG)).aemeasurable) (lev2_fin T f) ((ae_by f).mono fun h M => lev1 T M)

theorem lev3 (T : ∀ i, Tq (χp χ i) (Gp G i) B δ) (φ : Window1) {l : ℝ} (hl0 : 0 < l) (fin : ∀ i, TT φ.fn (χp χ i) (Gp G i) 2 (1 / 2) l ≠ ⊤) :
    ∫ f in Ioi (0 : ℝ), φ.fn (f / l) * f ^ (1 / 2 : ℝ) * l⁻¹ *
      ∫ h, (∫ t in Ioo 0 (sideLens 2 h).2, χ (t, (sideLens 2 h).2 - t) * G (state 2 (moveStart 2 .right t h))) ∂beadBy 2 3 .left f =
      ∑ i, ss i * (TT φ.fn (χp χ i) (Gp G i) 2 (1 / 2) l).toReal := by
  have e := fun i => lhs_TT (T i).cχ (T i).cG φ.nonneg hl0
  simp only [← e] at fin ⊢
  refine lin _ _ (fun i => ?_) fin ?_
  · simp only [by_NN (T i).cχ (T i).cG]
    have m1 : Measurable fun f : ℝ => ENNReal.ofReal (φ.fn (f / l) * f ^ (1 / 2 : ℝ) * l⁻¹) :=
      (((φ.cont.measurable.comp (measurable_id.div_const l)).mul (measurable_id.pow_const _)).mul_const _).ennreal_ofReal
    have m2 : Measurable fun f : ℝ => ENNReal.ofReal (f ^ (-(3 / 2) : ℝ)) := (measurable_id.pow_const _).ennreal_ofReal
    exact (m1.mul (m2.mul (mNN2 (T i)))).aemeasurable
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun f hf => ?_)
    have hf : 0 < f := hf
    rw [lev2 T f, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by have := φ.nonneg (f / l); positivity)]; ring

theorem rhs_real (T : ∀ i, Tq (χp χ i) (Gp G i) B δ) (fin : ∀ i, I2 (χp χ i) (Gp G i) ≠ ⊤) :
    ∫ h, χ (sideLens 2 h) * G (state 2 h) ∂D2 = ∑ i, ss i * (I2 (χp χ i) (Gp G i)).toReal := by
  have e := fun i => rhs_I2 (T i).cχ.measurable (cont_meas (T i).cG)
  simp only [← e] at fin ⊢
  obtain ⟨S, -, h1, -, h2⟩ := P435.exists_bd
  refine lin _ _ (fun i => ?_) fin (ae_of_all _ fun h => (two_sum _ _).symm)
  have mF : Measurable fun h => χp χ i (sideLens 2 h) * Gp G i (P435.st0 (P435.cn h)) :=
    ((T i).cχ.measurable.comp ((P281.measurable_len 2 .left).ennreal_toReal.prodMk (P281.measurable_len 2 .right).ennreal_toReal)).mul
      ((cont_meas (T i).cG).comp (P435.measurable_st0.comp P435.measurable_cn))
  exact mF.aemeasurable.congr ((h1.mono h2).mono fun h B => by simp only; rw [B.state])

/-- **`Q8_Z`.** -/
theorem Q8_Z_of : CriticalFK.S41.Q8_Z := by
  obtain ⟨κ, C, k0, kt, hC, H⟩ := const
  refine ⟨κ.toReal, ENNReal.toReal_pos k0 kt, fun φ χ G cχ hs hq cG bG => ?_⟩
  obtain ⟨B, δ, T⟩ := parts_tq cχ hs hq cG bG
  have T : ∀ i, Tq (χp χ i) (Gp G i) B δ := T
  have W := win_wq φ
  have h := fun i => H _ _ _ _ (T i) _ W
  have fin : ∀ l, 0 < l → ∀ i, TT φ.fn (χp χ i) (Gp G i) 2 (1 / 2) l ≠ ⊤ := fun l hl0 i =>
    (((h i).1 l hl0).trans_lt (ENNReal.mul_lt_top hC.lt_top (ENNReal.mul_lt_top (iw_fin W).lt_top (KD_lt (T i).t.St _)))).ne
  rw [rhs_real T fun i => (h i).2.1, ← win_int φ, Finset.mul_sum]
  have t : Tendsto (fun l => ∑ i, ss i * (TT φ.fn (χp χ i) (Gp G i) 2 (1 / 2) l).toReal) (𝓝[>] 0)
      (𝓝 (∑ i, ss i * (κ * (Iw φ.fn * I2 (χp χ i) (Gp G i))).toReal)) := tendsto_finset_sum _ fun i _ =>
    ((ENNReal.tendsto_toReal (ENNReal.mul_ne_top kt (ENNReal.mul_ne_top (iw_fin W) (h i).2.1))).comp (h i).2.2).const_mul _
  have e : ∑ i, ss i * (κ * (Iw φ.fn * I2 (χp χ i) (Gp G i))).toReal = ∑ i, κ.toReal * (Iw φ.fn).toReal * (ss i * (I2 (χp χ i) (Gp G i)).toReal) :=
    Finset.sum_congr rfl fun i _ => by rw [ENNReal.toReal_mul, ENNReal.toReal_mul]; ring
  rw [e] at t
  refine t.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with l hl0
  exact (lev3 T φ hl0 (fin l hl0)).symm

end CriticalFK.P433
