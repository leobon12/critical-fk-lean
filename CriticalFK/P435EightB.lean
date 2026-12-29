import CriticalFK.P435Eight

/-! P435, second cut, part 26: `Q8_Z` for the products of smoothed readings by area. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open CriticalFK.S41 (len bank moveStart D2 D3 sideLens beadBy quadrant state Window1)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P435

variable {w₁ : Win}

/-- The statement of `Q8_Z` with its constant. -/
def Q8at (C₀ : ℝ) : Prop := ∀ (φ : Window1) (χ : ℝ × ℝ → ℝ) (G : S04.DiskState → ℝ),
  Continuous χ → HasCompactSupport χ → tsupport χ ⊆ quadrant → Continuous G → (∃ C, ∀ x, |G x| ≤ C) →
  Tendsto (fun l : ℝ => ∫ f in Ioi (0 : ℝ), φ.fn (f / l) * f ^ (1 / 2 : ℝ) * l⁻¹ *
      ∫ h, (∫ t in Ioo 0 (sideLens 2 h).2, χ (t, (sideLens 2 h).2 - t) * G (state 2 (moveStart 2 .right t h))) ∂beadBy 2 3 .left f)
    (𝓝[>] 0) (𝓝 (C₀ * (∫ x, φ.fn x) * ∫ h, χ (sideLens 2 h) * G (state 2 h) ∂D2))

/-- The weight as a function with values in `[0,∞]`. -/
def en (φ : Window1) (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (φ.fn x)
theorem measurable_en (φ : Window1) : Measurable (en φ) := φ.cont.measurable.ennreal_ofReal

theorem ae_bd2 : ∀ᵐ h ∂D2, Bd h := by
  obtain ⟨G, -, g2, -, g4⟩ := exists_bd
  exact g2.mono g4

theorem measurable_WWF {B : HField → ℝ≥0∞} (hB : Measurable B) {ψ : ℝ → ℝ≥0∞} (hψ : Measurable ψ) :
    Measurable fun h => w₁.fn (ENNReal.ofReal (len 2 .left h).toReal) * B h * ψ (len 2 .right h).toReal :=
  ((w₁.cont.measurable.comp (meas_rl .left).ennreal_ofReal).mul hB).mul (hψ.comp (meas_rl .right))

/-- `Q8_Z` for one test of the state. -/
theorem q8_cls {C₀ : ℝ} (hC₀ : 0 < C₀) (hZ : Q8at C₀) (h8 : CriticalFK.S41.Q8_bound) {G : S04.DiskState → ℝ} (H : Cls G) (φ ψ : Window1)
    {l : ℕ → ℝ} (hl : ∀ n, 0 < l n) (h0 : Tendsto l atTop (𝓝 0)) :
    Tendsto (fun n => UU w₁ (tg G) (l n) (en φ) (en ψ)) atTop (𝓝 (ENNReal.ofReal C₀ * (∫⁻ x in Ioi 0, en φ x) * WW w₁ (tg G) (en ψ))) := by
  obtain ⟨M, K, -, hK, -⟩ := H.bdd
  have hs := chi_supp (w₁ := w₁) ψ
  have h1 := (hZ φ (chi w₁ ψ) G (chi_cont ψ) hs.1 hs.2 H.cont ⟨K, fun d => by rw [abs_of_nonneg (H.nn _)]; exact hK d⟩).comp
    (tendsto_nhdsWithin_iff.2 ⟨h0, Eventually.of_forall hl⟩)
  have h2 := ENNReal.tendsto_ofReal h1
  have e1 : ∫ h, chi w₁ ψ (sideLens 2 h) * G (state 2 h) ∂D2 = (WW w₁ (tg G) (en ψ)).toReal := by
    have e : ∫ h, chi w₁ ψ (sideLens 2 h) * G (state 2 h) ∂D2 = ∫ h, chi w₁ ψ (sideLens 2 h) * G (st0 (cn h)) ∂D2 :=
      integral_congr_ae (ae_bd2.mono fun h hh => congrArg (fun d => chi w₁ ψ (sideLens 2 h) * G d) hh.state)
    have m2 : Measurable fun h => chi w₁ ψ (sideLens 2 h) := (chi_cont ψ).measurable.comp measurable_lens
    rw [e, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun t => mul_nonneg (chi_nonneg ψ _) (H.nn _)) (m2.mul H.cn_meas).aestronglyMeasurable]
    congr 1
    refine lintegral_congr fun h => ?_
    rw [ENNReal.ofReal_mul (chi_nonneg ψ _)]
    unfold chi
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, win_ofReal, mul_right_comm]; rfl
  have hW : WW w₁ (tg G) (en ψ) ≠ ⊤ := by
    obtain ⟨C, hC, h⟩ := WW_le (w₁ := w₁) (B := tg G) (b := ENNReal.ofReal K) fun g => ENNReal.ofReal_le_ofReal (hK _)
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top) (win_lint ψ).2) (h _ (measurable_en ψ))
  have e2 : ENNReal.ofReal (C₀ * (∫ x, φ.fn x) * ∫ h, chi w₁ ψ (sideLens 2 h) * G (state 2 h) ∂D2) =
      ENNReal.ofReal C₀ * (∫⁻ x in Ioi 0, en φ x) * WW w₁ (tg G) (en ψ) := by
    rw [e1, ENNReal.ofReal_mul (mul_nonneg hC₀.le (integral_nonneg φ.nonneg)), ENNReal.ofReal_mul hC₀.le, ENNReal.ofReal_toReal hW]
    unfold en; rw [(win_lint φ).1]
  rw [e2] at h2
  refine h2.congr fun n => ?_
  exact q8_left h8 H φ ψ (hl n)

/-! ## Products of readings -/

/-- A smoothed test. -/
def smt (q : ℕ × List Cj) : Tst := ⟨sm q.1 (tl q.2), ct_sm q.1 (ct_tl q.2)⟩

/-- The window on the area, as a function of the state. -/
def GW (w : Win) (d : S04.DiskState) : ℝ := (w.fn (ENNReal.ofReal (ms d))).toReal

theorem cls_GW (w : Win) : Cls (GW w) := by
  refine ⟨(win_real w).comp ms_cont, fun d => ENNReal.toReal_nonneg, max w.hi 0, w.sup, le_max_right _ _, fun d => ?_, fun d hd => ?_⟩
  · exact ENNReal.toReal_mono ENNReal.coe_ne_top (w.le _)
  · have h1 : 0 < ms d := (le_max_right _ _).trans_lt hd
    have : w.fn (ENNReal.ofReal (ms d)) = 0 := w.big (fun h => absurd ((le_max_left _ _).trans_lt hd) (not_lt.2 h.2)) h1
    unfold GW; rw [this]; rfl

theorem Ag_prL {g : HField} (A : Af g) (w : Win) (Ls : List (ℕ × List Cj)) : Ag w (Ls.map smt) g = ENNReal.ofReal (GW w (st0 g)) * prL Ls g := by
  unfold GW
  rw [ms_st0 A, win_ofReal]
  unfold Ag pk
  by_cases h : at' g ∈ Icc (ENNReal.ofReal w.lo) (ENNReal.ofReal w.hi)
  · congr 1
    unfold prL
    rw [List.map_map, List.map_map]
    congr 1
    refine List.map_congr_left fun q _ => ?_
    exact min_eq_left ((wr_le (ct_sm q.1 (ct_tl q.2)).le g).trans h.2)
  · rw [w.out _ h, zero_mul, zero_mul]

theorem Bd.cn_Ag {g : HField} (H : Bd g) (w : Win) (Ls : List Tst) : Ag w Ls (cn g) = Ag w Ls g := by
  unfold Ag
  rw [H.cn_at]
  congr 1
  exact List.map_congr_left fun Θ _ => H.cn_wr Θ.2.meas

/-- The density. -/
def dq (w₁ : Win) (l : ℝ) (κ ψ : ℝ → ℝ≥0∞) (q : HField × ℝ) : ℝ≥0∞ :=
  {q : HField × ℝ | q.2 ∈ Ioo 0 (len 2 .right q.1).toReal}.indicator (fun q =>
    (ENNReal.ofReal l⁻¹ * (ENNReal.ofReal ((len 2 .left q.1).toReal ^ (1 / 2 : ℝ)) * κ ((len 2 .left q.1).toReal / l))) *
      (w₁.fn (ENNReal.ofReal q.2) * ψ ((len 2 .right q.1).toReal - q.2))) q

theorem meas_dom : MeasurableSet {q : HField × ℝ | q.2 ∈ Ioo 0 (len 2 .right q.1).toReal} :=
  (measurableSet_lt measurable_const measurable_snd).inter (measurableSet_lt measurable_snd ((meas_rl .right).comp measurable_fst))

theorem measurable_dq (l : ℝ) {κ ψ : ℝ → ℝ≥0∞} (hκ : Measurable κ) (hψ : Measurable ψ) : Measurable (dq w₁ l κ ψ) := by
  refine Measurable.indicator (Measurable.mul (measurable_const.mul (Measurable.mul (ENNReal.measurable_ofReal.comp (((meas_rl .left).comp measurable_fst).pow_const _)) ?_))
    (Measurable.mul (w₁.cont.measurable.comp measurable_snd.ennreal_ofReal) ?_)) meas_dom
  · exact hκ.comp (((meas_rl .left).comp measurable_fst).div_const _)
  · exact hψ.comp (((meas_rl .right).comp measurable_fst).sub measurable_snd)

/-- The canonical field of the moved bead. -/
def mq (q : HField × ℝ) : HField := cn (moveStart 2 .right q.2 q.1)
theorem measurable_mq : Measurable mq :=
  Measurable.comp (g := cn) (f := fun q : HField × ℝ => moveStart 2 .right q.2 q.1) measurable_cn (P430.measurable_moveStart .right)

/-- The law of the canonical field of the moved bead. -/
def nuN (w₁ : Win) (l : ℝ) (κ ψ : ℝ → ℝ≥0∞) : Measure HField := ((D3.prod volume).withDensity (dq w₁ l κ ψ)).map mq

theorem sig3 : SigmaFinite D3 := by have := P291.sigma_three; rwa [show (2 : ℝ) ^ 2 - 1 = 3 by norm_num] at this

theorem nuN_int (l : ℝ) {κ ψ : ℝ → ℝ≥0∞} (hκ : Measurable κ) (hψ : Measurable ψ) (hf : ∀ x, κ x ≠ ⊤) {Φ : HField → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ g, Φ g ∂nuN w₁ l κ ψ = UU w₁ (fun g => Φ (cn g)) l κ ψ := by
  have s3 := sig3
  have md := measurable_dq (w₁ := w₁) l hκ hψ
  have m2 : Measurable fun q => Φ (mq q) := hΦ.comp measurable_mq
  unfold nuN
  rw [lintegral_map hΦ measurable_mq]
  have e := lintegral_withDensity_eq_lintegral_mul (D3.prod (volume : Measure ℝ)) md m2
  refine e.trans ?_
  rw [lintegral_prod _ (md.mul m2).aemeasurable]
  refine lintegral_congr fun h => ?_
  have hc : ENNReal.ofReal l⁻¹ * (ENNReal.ofReal ((len 2 .left h).toReal ^ (1 / 2 : ℝ)) * κ ((len 2 .left h).toReal / l)) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hf _))
  unfold Wt
  rw [← lintegral_const_mul' _ _ hc, ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun t => ?_
  show dq w₁ l κ ψ (h, t) * Φ (cn (moveStart 2 .right t h)) = _
  unfold dq
  by_cases ht : t ∈ Ioo 0 (len 2 .right h).toReal
  · rw [indicator_of_mem ht, indicator_of_mem (show (h, t) ∈ {q : HField × ℝ | q.2 ∈ Ioo 0 (len 2 .right q.1).toReal} from ht)]
    simp only []; ring
  · rw [indicator_of_notMem ht, indicator_of_notMem (show (h, t) ∉ {q : HField × ℝ | q.2 ∈ Ioo 0 (len 2 .right q.1).toReal} from ht), zero_mul]

theorem en_ne (φ : Window1) (x : ℝ) : en φ x ≠ ⊤ := ENNReal.ofReal_ne_top

theorem std2 : StandardBorelSpace (HField × ℝ) := by have := std_field; infer_instance

theorem ae_moved {p : HField → Prop} (h : ∀ g, Bd g → p g) : ∀ᵐ q ∂D3.prod (volume : Measure ℝ), q.2 ∈ Ioo 0 (len 2 .right q.1).toReal → p (moveStart 2 .right q.2 q.1) := by
  have s3 := sig3
  exact ((Measure.quasiMeasurePreserving_fst (μ := D3) (ν := (volume : Measure ℝ))).ae ae_mv).mono fun q hq ht => h _ (hq.move ht.1 ht.2).1

theorem nuN_af (l : ℝ) {κ ψ : ℝ → ℝ≥0∞} (hκ : Measurable κ) (hψ : Measurable ψ) : ∀ᵐ g ∂nuN w₁ l κ ψ, Af g := by
  have s3 := sig3
  have := std2
  have := std_field
  refine S34J1.ae_map' measurable_mq ((ae_withDensity_iff (measurable_dq l hκ hψ)).2 ((ae_moved (p := fun g => Af (cn g)) fun g B => B.cn_af).mono fun q hq h0 => hq ?_))
  by_contra hn
  exact h0 (indicator_of_notMem (show q ∉ {q : HField × ℝ | q.2 ∈ Ioo 0 (len 2 .right q.1).toReal} from hn) _)

/-- The limit law. -/
def nu0 (w₁ : Win) (c : ℝ≥0∞) (ψ : ℝ → ℝ≥0∞) : Measure HField :=
  (c • D2.withDensity fun h => w₁.fn (ENNReal.ofReal (len 2 .left h).toReal) * ψ (len 2 .right h).toReal).map cn

theorem nu0_int (c : ℝ≥0∞) {ψ : ℝ → ℝ≥0∞} (hψ : Measurable ψ) {Φ : HField → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ g, Φ g ∂nu0 w₁ c ψ = c * WW w₁ (fun g => Φ (cn g)) ψ := by
  have m1 : Measurable fun h => w₁.fn (ENNReal.ofReal (len 2 .left h).toReal) * ψ (len 2 .right h).toReal :=
    (w₁.cont.measurable.comp (meas_rl .left).ennreal_ofReal).mul (hψ.comp (meas_rl .right))
  unfold nu0
  rw [lintegral_map hΦ measurable_cn, lintegral_smul_measure, smul_eq_mul]
  congr 1
  refine (lintegral_withDensity_eq_lintegral_mul D2 m1 (hΦ.comp measurable_cn)).trans (lintegral_congr fun h => ?_)
  show _ * _ * Φ (cn h) = _ * Φ (cn h) * _
  ring

theorem sig2 : SFinite D2 := by unfold S41.D2; infer_instance

theorem nu0_af (c : ℝ≥0∞) {ψ : ℝ → ℝ≥0∞} : ∀ᵐ g ∂nu0 w₁ c ψ, Af g := by
  have := std_field
  have := sig2
  refine S34J1.ae_map' measurable_cn ?_
  refine Measure.ae_smul_measure ?_ _
  exact (withDensity_absolutelyContinuous _ _).ae_le (ae_bd2.mono fun h hh => hh.cn_af)

theorem Wt_congr {B B' : HField → ℝ≥0∞} (h : ∀ g, Bd g → B g = B' g) (ψ : ℝ → ℝ≥0∞) {k : HField} (M : Mv k) : Wt w₁ B ψ k = Wt w₁ B' ψ k :=
  setLIntegral_congr_fun measurableSet_Ioo fun t ht => by simp only [h _ (M.move ht.1 ht.2).1]

theorem UU_congr {B B' : HField → ℝ≥0∞} (h : ∀ g, Bd g → B g = B' g) (l : ℝ) (κ ψ : ℝ → ℝ≥0∞) : UU w₁ B l κ ψ = UU w₁ B' l κ ψ :=
  lintegral_congr_ae (ae_mv.mono fun k M => by simp only [Wt_congr h ψ M])

theorem WW_congr {B B' : HField → ℝ≥0∞} (h : ∀ g, Bd g → B g = B' g) (ψ : ℝ → ℝ≥0∞) : WW w₁ B ψ = WW w₁ B' ψ :=
  lintegral_congr_ae (ae_bd2.mono fun k M => by simp only [h k M])

/-- **`Q8_Z` for the products of smoothed readings.** -/
theorem q8_list {C₀ : ℝ} (hC₀ : 0 < C₀) (hZ : Q8at C₀) (h8 : CriticalFK.S41.Q8_bound) (w : Win) (Ls : List (ℕ × List Cj)) (φ ψ : Window1)
    {l : ℕ → ℝ} (hl : ∀ n, 0 < l n) (h0 : Tendsto l atTop (𝓝 0)) :
    Tendsto (fun n => UU w₁ (Ag w (Ls.map smt)) (l n) (en φ) (en ψ)) atTop
      (𝓝 (ENNReal.ofReal C₀ * (∫⁻ x in Ioi 0, en φ x) * WW w₁ (Ag w (Ls.map smt)) (en ψ))) := by
  have mφ := measurable_en φ
  have mψ := measurable_en ψ
  set c : ℝ≥0∞ := ENNReal.ofReal C₀ * ∫⁻ x in Ioi 0, en φ x with hc
  have hcf : c ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (win_lint φ).2
  have m1 : ∀ G, Cls G → Measurable fun g => ENNReal.ofReal (G (st0 g)) := fun G H => H.meas.ennreal_ofReal
  have f1 : ∀ n, IsFiniteMeasure (nuN w₁ (l n) (en φ) (en ψ)) := fun n => ⟨by
    obtain ⟨C, hC, h⟩ := UU_le (B := fun _ => 1) (b := 1) w₁ h8 measurable_const (fun _ => le_rfl) ENNReal.one_ne_top
    rw [← lintegral_one, nuN_int (l n) mφ mψ (en_ne φ) measurable_const]
    exact (h (l n) (hl n) _ _ mφ mψ).trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top hC.lt_top (win_lint φ).2.lt_top) (win_lint ψ).2.lt_top)⟩
  have f0 : IsFiniteMeasure (nu0 w₁ c (en ψ)) := ⟨by
    obtain ⟨C, hC, h⟩ := WW_le (w₁ := w₁) (B := fun _ => 1) (b := 1) fun _ => le_rfl
    rw [← lintegral_one, nu0_int c mψ measurable_const]
    exact ENNReal.mul_lt_top hcf.lt_top ((h _ mψ).trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top hC.lt_top ENNReal.one_lt_top) (win_lint ψ).2.lt_top))⟩
  have key := prod_lim f1 f0 (fun n => nuN_af (l n) mφ mψ) (nu0_af c) (fun G H => by
    rw [nu0_int c mψ (m1 G H), funext fun n => nuN_int (l n) mφ mψ (en_ne φ) (m1 G H)]
    exact q8_cls hC₀ hZ h8 H φ ψ hl h0) Ls (GW w) (cls_GW w)
  have m2 : Measurable fun g => ENNReal.ofReal (GW w (st0 g)) * prL Ls g := (m1 _ (cls_GW w)).mul (measurable_prL Ls)
  have e : ∀ g, Bd g → ENNReal.ofReal (GW w (st0 (cn g))) * prL Ls (cn g) = Ag w (Ls.map smt) g := fun g B => by
    rw [← Ag_prL B.cn_af, B.cn_Ag]
  rw [nu0_int c mψ m2, WW_congr e, funext fun n => nuN_int (l n) mφ mψ (en_ne φ) m2, funext fun n => UU_congr e (l n) (en φ) (en ψ)] at key
  exact key

end CriticalFK.P435
