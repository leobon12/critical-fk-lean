import CriticalFK.P455Joint
import CriticalFK.P455Cyl

/-! # P455, part 9. Both sides of the corner path: two bridges of the same length -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P455

variable {n1 : ℝ → ℝ → ℝ≥0∞} {μ : Measure SP} {M : ℝ × ℝ → Measure SP}

abbrev Zz := (ℝ × ℝ) × ℝ
/-- Lebesgue measure on starts and length. -/
def qT : Measure Zz := (volume.restrict S41.quadrant).prod (volume.restrict (Ioi (0 : ℝ)))
instance : SFinite qT := by unfold qT; infer_instance

def pairLaw (z : ℝ × ℝ) : Measure (Zz × SP × SP) :=
  (S07.cornerLaw z).map fun v => ((z, len v), sl v.2, sr v.2)

lemma measurable_sides (z : ℝ × ℝ) : Measurable fun v : S07.CornerPath => ((z, len v), sl v.2, sr v.2) :=
  (measurable_const.prodMk measurable_len).prodMk
    ((measurable_sl.comp measurable_snd).prodMk (measurable_sr.comp measurable_snd))

lemma measurable_pairLaw : Measurable pairLaw :=
  measurable_mapk measurable_corner (P165.cornerLaw_mass P149.L5_1_of)
    (f := fun p : (ℝ × ℝ) × S07.CornerPath => ((p.1, len p.2), sl p.2.2, sr p.2.2))
    ((measurable_fst.prodMk (measurable_len.comp measurable_snd)).prodMk
      ((measurable_sl.comp measurable_snd.snd).prodMk (measurable_sr.comp measurable_snd.snd)))

def AA (k : ℝ≥0∞) : Measure (Zz × SP × SP) := k • ((volume.restrict S41.quadrant).withDensity wt).bind pairLaw

lemma lintegral_AA (k : ℝ≥0∞) {Φ : Zz × SP × SP → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ q, Φ q ∂AA k = k * ∫⁻ z in S41.quadrant, wt z * ∫⁻ v, Φ ((z, len v), sl v.2, sr v.2) ∂S07.cornerLaw z := by
  have h1 : Measurable fun z => ∫⁻ q, Φ q ∂pairLaw z :=
    (Measure.measurable_lintegral hΦ).comp measurable_pairLaw
  rw [AA, lintegral_smul_measure, Measure.lintegral_bind measurable_pairLaw.aemeasurable hΦ.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ measurable_wt h1, smul_eq_mul]
  congr 1
  refine lintegral_congr fun z => ?_
  rw [Pi.mul_apply, pairLaw, lintegral_map hΦ (measurable_sides z)]

lemma AA_finite {k : ℝ≥0∞} (hk : k < ⊤) : IsFiniteMeasure (AA k) := by
  refine ⟨?_⟩
  have h : AA k univ = ∫⁻ q, (1 : Zz × SP × SP → ℝ≥0∞) q ∂AA k := by simp
  rw [h, lintegral_AA k measurable_one]
  refine ENNReal.mul_lt_top hk ((lintegral_mono fun z => ?_).trans_lt wt_mass)
  simp only [Pi.one_apply, lintegral_one]
  exact mul_le_of_le_one_right zero_le (P165.cornerLaw_mass P149.L5_1_of z)

/-- Density of starts and length. -/
def rB (n1 : ℝ → ℝ → ℝ≥0∞) (q : Zz) : ℝ≥0∞ := wC q.1 * (n1 q.1.1 q.2 * n1 q.1.2 q.2)

lemma measurable_rB (hn : Measurable fun p : ℝ × ℝ => n1 p.1 p.2) : Measurable (rB n1) :=
  (measurable_wC.comp measurable_fst).mul ((hn.comp (measurable_fst.fst.prodMk measurable_snd)).mul
    (hn.comp (measurable_fst.snd.prodMk measurable_snd)))

def twoLaw (M : ℝ × ℝ → Measure SP) (q : Zz) : Measure (Zz × SP × SP) :=
  ((M (q.1.1, q.2)).prod (M (q.1.2, q.2))).map fun x => (q, x)

lemma measurable_twoLaw (hm : Measurable M) (hp : ∀ p, IsProbabilityMeasure (M p)) : Measurable (twoLaw M) := by
  let K1 : Kernel Zz SP := ⟨fun q => M (q.1.1, q.2), hm.comp (measurable_fst.fst.prodMk measurable_snd)⟩
  let K2 : Kernel Zz SP := ⟨fun q => M (q.1.2, q.2), hm.comp (measurable_fst.snd.prodMk measurable_snd)⟩
  have h1 : IsMarkovKernel K1 := ⟨fun q => hp _⟩
  have h2 : IsMarkovKernel K2 := ⟨fun q => hp _⟩
  have h : Measurable fun q : Zz => (M (q.1.1, q.2)).prod (M (q.1.2, q.2)) := by
    have e : (fun q : Zz => (M (q.1.1, q.2)).prod (M (q.1.2, q.2))) = fun q => (K1 ×ₖ K2) q := by
      funext q; rw [Kernel.prod_apply]; rfl
    rw [e]; exact (K1 ×ₖ K2).measurable
  exact measurable_mapk h (fun q => by
    have := hp (q.1.1, q.2); have := hp (q.1.2, q.2); exact prob_le_one) (f := id) measurable_id

def BB (n1 : ℝ → ℝ → ℝ≥0∞) (M : ℝ × ℝ → Measure SP) : Measure (Zz × SP × SP) :=
  (qT.withDensity (rB n1)).bind (twoLaw M)

lemma lintegral_BB (hn : Measurable fun p : ℝ × ℝ => n1 p.1 p.2) (hm : Measurable M)
    (hp : ∀ p, IsProbabilityMeasure (M p)) {G : Zz → ℝ≥0∞} {F1 F2 : SP → ℝ≥0∞} (hG : Measurable G)
    (hF1 : Measurable F1) (hF2 : Measurable F2) :
    ∫⁻ q, G q.1 * (F1 q.2.1 * F2 q.2.2) ∂BB n1 M = ∫⁻ z in S41.quadrant, ∫⁻ T in Ioi (0 : ℝ),
      rB n1 (z, T) * (G (z, T) * ((∫⁻ x, F1 x ∂M (z.1, T)) * ∫⁻ x, F2 x ∂M (z.2, T))) := by
  have hΦ : Measurable fun q : Zz × SP × SP => G q.1 * (F1 q.2.1 * F2 q.2.2) :=
    (hG.comp measurable_fst).mul ((hF1.comp measurable_snd.fst).mul (hF2.comp measurable_snd.snd))
  have h1 : Measurable fun z => ∫⁻ q, G q.1 * (F1 q.2.1 * F2 q.2.2) ∂twoLaw M z :=
    (Measure.measurable_lintegral hΦ).comp (measurable_twoLaw hm hp)
  have hi : ∀ F : SP → ℝ≥0∞, Measurable F → Measurable fun p => ∫⁻ x, F x ∂M p := fun F hF =>
    (Measure.measurable_lintegral hF).comp hm
  have h2 : ∀ q, ∫⁻ q, G q.1 * (F1 q.2.1 * F2 q.2.2) ∂twoLaw M q =
      G q * ((∫⁻ x, F1 x ∂M (q.1.1, q.2)) * ∫⁻ x, F2 x ∂M (q.1.2, q.2)) := by
    intro q
    have := hp (q.1.1, q.2); have := hp (q.1.2, q.2)
    have hFF : Measurable fun x : SP × SP => F1 x.1 * F2 x.2 :=
      (hF1.comp measurable_fst).mul (hF2.comp measurable_snd)
    rw [twoLaw, lintegral_map hΦ measurable_prodMk_left]
    dsimp only
    rw [lintegral_const_mul _ hFF, lintegral_prod_mul hF1.aemeasurable hF2.aemeasurable]
  rw [BB, Measure.lintegral_bind (measurable_twoLaw hm hp).aemeasurable hΦ.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_rB hn) h1, qT, lintegral_prod _
      ((measurable_rB hn).mul h1).aemeasurable]
  simp only [Pi.mul_apply, h2]

/-- One term of the sum over the last time. -/
def term (n1 : ℝ → ℝ → ℝ≥0∞) (μ : Measure SP) (C : Set Zz) (I : Finset ℝ≥0) (S1 S2 : ℝ≥0 → Set ℝ) (t : ℝ≥0)
    (q : Zz) : ℝ≥0∞ := wC q.1 * ((C.indicator 1 q * (Last I t).indicator (1 : ℝ → ℝ≥0∞) q.2) *
  (R n1 μ t t ((Pre I S1 t).indicator 1) (q.1.1, q.2) * R n1 μ t t ((Pre I S2 t).indicator 1) (q.1.2, q.2)))

lemma measurable_term [SFinite μ] (hn : Measurable fun p : ℝ × ℝ => n1 p.1 p.2) {C : Set Zz} (hC : MeasurableSet C)
    (I : Finset ℝ≥0) {S1 S2 : ℝ≥0 → Set ℝ} (hS1 : ∀ r, MeasurableSet (S1 r)) (hS2 : ∀ r, MeasurableSet (S2 r))
    (t : ℝ≥0) : Measurable (term n1 μ C I S1 S2 t) :=
  (measurable_wC.comp measurable_fst).mul (((measurable_one.indicator hC).mul
    ((measurable_one.indicator (measurableSet_Last I t)).comp measurable_snd)).mul
    (((measurable_R hn t t (measurable_one.indicator (measurableSet_Pre I hS1 t))).comp
      (measurable_fst.fst.prodMk measurable_snd)).mul
     ((measurable_R hn t t (measurable_one.indicator (measurableSet_Pre I hS2 t))).comp
      (measurable_fst.snd.prodMk measurable_snd))))

lemma box_eq {C : Set Zz} {E1 E2 : Set SP} (q : Zz × SP × SP) :
    (C ×ˢ E1 ×ˢ E2).indicator (1 : Zz × SP × SP → ℝ≥0∞) q =
      C.indicator 1 q.1 * (E1.indicator (1 : SP → ℝ≥0∞) q.2.1 * E2.indicator (1 : SP → ℝ≥0∞) q.2.2) := by
  by_cases h1 : q.1 ∈ C <;> by_cases h2 : q.2.1 ∈ E1 <;> by_cases h3 : q.2.2 ∈ E2 <;>
    simp [indicator, h1, h2, h3]

theorem AA_box (hn : Measurable fun p : ℝ × ℝ => n1 p.1 p.2) (hμ : S42.IsCauchySide μ)
    (hH : S42.Harmonic n1 μ) {k : ℝ≥0∞} (hk : Prodk n1 k) (hkt : k < ⊤) {C : Set Zz} (hC : MeasurableSet C)
    {I : Finset ℝ≥0} (h0 : (0 : ℝ≥0) ∈ I) {S1 S2 : ℝ≥0 → Set ℝ} (hS1 : ∀ r, MeasurableSet (S1 r))
    (hS2 : ∀ r, MeasurableSet (S2 r)) : AA k (C ×ˢ Cyl I S1 ×ˢ Cyl I S2) =
      ∫⁻ z in S41.quadrant, ∫⁻ T in Ioi (0 : ℝ), ∑ t ∈ I, term n1 μ C I S1 S2 t (z, T) := by
  have := hμ.prob
  have hB : MeasurableSet (C ×ˢ Cyl I S1 ×ˢ Cyl I S2) :=
    hC.prod ((measurableSet_Cyl I hS1).prod (measurableSet_Cyl I hS2))
  rw [← lintegral_indicator_one hB, lintegral_AA k (measurable_one.indicator hB)]
  rw [← lintegral_const_mul' _ _ hkt.ne]
  refine lintegral_congr_ae ((ae_restrict_iff' measurableSet_quadrant).2 ?_)
  have hkey : ∀ᵐ z : ℝ × ℝ, ∀ t ∈ I, _ := (Finset.eventually_all I).2 fun t _ => key hn hμ hH hk hkt t
  filter_upwards [good_corner hμ, hkey] with z hg hkey hz
  have hgT : ∀ t, Measurable fun T : ℝ => C.indicator (1 : Zz → ℝ≥0∞) (z, T) * (Last I t).indicator (1 : ℝ → ℝ≥0∞) T :=
    fun t => ((measurable_one.indicator hC).comp measurable_prodMk_left).mul
      (measurable_one.indicator (measurableSet_Last I t))
  let ψ : ℝ≥0 → S07.CornerPath → ℝ≥0∞ := fun t v =>
    (C.indicator (1 : Zz → ℝ≥0∞) (z, len v) * (Last I t).indicator (1 : ℝ → ℝ≥0∞) (len v)) *
      ((Pre I S1 t).indicator 1 (stop t (sl v.2)) * (Pre I S2 t).indicator 1 (stop t (sr v.2)))
  have hψ : ∀ t, Measurable (ψ t) := fun t => ((hgT t).comp measurable_len).mul
    (((measurable_one.indicator (measurableSet_Pre I hS1 t)).comp ((measurable_stop t).comp
      (measurable_sl.comp measurable_snd))).mul ((measurable_one.indicator (measurableSet_Pre I hS2 t)).comp
      ((measurable_stop t).comp (measurable_sr.comp measurable_snd))))
  have e1 : ∫⁻ v, (C ×ˢ Cyl I S1 ×ˢ Cyl I S2).indicator (1 : Zz × SP × SP → ℝ≥0∞) ((z, len v), sl v.2, sr v.2)
      ∂S07.cornerLaw z = ∑ t ∈ I, ∫⁻ v, ψ t v ∂S07.cornerLaw z := by
    rw [← lintegral_finsetSum _ fun t _ => hψ t]
    refine lintegral_congr_ae ?_
    filter_upwards [hg hz] with v hv
    have p1 := isPath_of_good (p := (z.1, len v)) ⟨hz.1, hv.2.2⟩ hv.1
    have p2 := isPath_of_good (p := (z.2, len v)) ⟨hz.2, hv.2.2⟩ hv.2.1
    rw [box_eq, cyl_sum h0 S1 S2 hv.2.2 p1.2.2.1 p2.2.2.1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [ψ, mul_assoc]
  have hte : ∀ t, Measurable fun T : ℝ => term n1 μ C I S1 S2 t (z, T) := fun t =>
    (measurable_term hn hC I hS1 hS2 t).comp measurable_prodMk_left
  rw [e1, lintegral_finsetSum _ fun t _ => hte t, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  have h1 := hkey t ht hz (fun T => C.indicator (1 : Zz → ℝ≥0∞) (z, T) * (Last I t).indicator (1 : ℝ → ℝ≥0∞) T)
    _ _ (hgT t) (measurableSet_Pre I hS1 t) (measurableSet_Pre I hS2 t)
  have e2 : ∫⁻ v, ψ t v ∂S07.cornerLaw z = ∫⁻ v in {v | (t : ℝ) < len v}, ψ t v ∂S07.cornerLaw z := by
    rw [← lintegral_indicator (measurableSet_lt measurable_const measurable_len)]
    refine lintegral_congr fun v => ?_
    by_cases hv : (t : ℝ) < len v
    · rw [indicator_of_mem (show v ∈ {v | (t : ℝ) < len v} from hv)]
    · rw [indicator_of_notMem (show v ∉ {v | (t : ℝ) < len v} from hv)]
      have : len v ∉ Last I t := fun h => hv h.1
      simp [ψ, this]
  have hRR : Measurable fun T : ℝ => (C.indicator (1 : Zz → ℝ≥0∞) (z, T) * (Last I t).indicator (1 : ℝ → ℝ≥0∞) T) *
      (R n1 μ t t ((Pre I S1 t).indicator 1) (z.1, T) * R n1 μ t t ((Pre I S2 t).indicator 1) (z.2, T)) :=
    (hgT t).mul (((measurable_R hn t t (measurable_one.indicator (measurableSet_Pre I hS1 t))).comp
      measurable_prodMk_left).mul ((measurable_R hn t t (measurable_one.indicator (measurableSet_Pre I hS2 t))).comp
      measurable_prodMk_left))
  rw [e2, mul_left_comm]
  refine (congrArg (wt z * ·) h1).trans ?_
  dsimp only [term]
  rw [lintegral_const_mul _ hRR, wC, mul_assoc]
  congr 2
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun T => ?_
  by_cases hT : T ∈ Last I t
  · have h2 : (t : ℝ) < T := hT.1
    rw [indicator_of_mem (show T ∈ Ioi (t : ℝ) from h2),
      indicator_of_mem (show T ∈ Ioi (0 : ℝ) from (NNReal.coe_nonneg t).trans_lt h2)]
  · simp [indicator, hT]

theorem BB_box (hn : Measurable fun p : ℝ × ℝ => n1 p.1 p.2) (hμ : S42.IsCauchySide μ)
    (hM : S42.IsBridge n1 μ M) {C : Set Zz} (hC : MeasurableSet C)
    {I : Finset ℝ≥0} (h0 : (0 : ℝ≥0) ∈ I) {S1 S2 : ℝ≥0 → Set ℝ} (hS1 : ∀ r, MeasurableSet (S1 r))
    (hS2 : ∀ r, MeasurableSet (S2 r)) : BB n1 M (C ×ˢ Cyl I S1 ×ˢ Cyl I S2) =
      ∫⁻ z in S41.quadrant, ∫⁻ T in Ioi (0 : ℝ), ∑ t ∈ I, term n1 μ C I S1 S2 t (z, T) := by
  have := hμ.prob
  have hB : MeasurableSet (C ×ˢ Cyl I S1 ×ˢ Cyl I S2) :=
    hC.prod ((measurableSet_Cyl I hS1).prod (measurableSet_Cyl I hS2))
  have hc1 : Measurable ((Cyl I S1).indicator (1 : SP → ℝ≥0∞)) := measurable_one.indicator (measurableSet_Cyl I hS1)
  have hc2 : Measurable ((Cyl I S2).indicator (1 : SP → ℝ≥0∞)) := measurable_one.indicator (measurableSet_Cyl I hS2)
  rw [← lintegral_indicator_one hB, lintegral_congr box_eq,
    lintegral_BB hn hM.meas hM.prob (measurable_one.indicator hC) hc1 hc2]
  -- the two clauses of the bridge
  have h1 : ∀ᵐ p : ℝ × ℝ, p ∈ S41.quadrant → (∀ᵐ x ∂M p, ∀ r : ℝ≥0, p.2 ≤ (r : ℝ) → x.val r = 0) ∧
      ∀ t ∈ I, (t : ℝ) < p.2 → ∀ F : SP → ℝ≥0∞, Measurable F →
        n1 p.1 p.2 * ∫⁻ x, F (stop t x) ∂M p = R n1 μ t t F p := by
    have hpre : ∀ᵐ p : ℝ × ℝ, ∀ t ∈ I, p ∈ S41.quadrant → (t : ℝ) < p.2 → ∀ F : SP → ℝ≥0∞, Measurable F →
        n1 p.1 p.2 * ∫⁻ x, F (stop t x) ∂M p = R n1 μ t t F p := by
      refine (Finset.eventually_all I).2 fun t _ => ?_
      filter_upwards [(ae_restrict_iff' measurableSet_quadrant).1 (hM.pre t),
        Measure.quasiMeasurePreserving_fst.ae (ae_srv (ν := μ) t)] with p h1 h2 hp ht F hF
      obtain ⟨F', hF', rfl⟩ : ∃ F' : (ℝ≥0 → ℝ) → ℝ≥0∞, Measurable F' ∧ F = fun x => F' x.val :=
        exists_ext hF
      exact (h1 hp ht F' hF').trans (pre_iff (F := fun x : SP => F' x.val) h2)
    filter_upwards [(ae_restrict_iff' measurableSet_quadrant).1 hM.path, hpre] with p h1 h2 hp
    exact ⟨by filter_upwards [h1 hp] with x hx using hx.2.2.1, fun t ht => h2 t ht hp⟩
  refine lintegral_congr_ae ((ae_restrict_iff' measurableSet_quadrant).2 ?_)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_line h1),
    Measure.quasiMeasurePreserving_snd.ae (ae_line h1)] with z h1 h2 hz
  refine lintegral_congr_ae ((ae_restrict_iff' measurableSet_Ioi).2 ?_)
  filter_upwards [h1, h2] with T h1 h2 hT
  obtain ⟨a1, b1⟩ := h1 ⟨hz.1, hT⟩
  obtain ⟨a2, b2⟩ := h2 ⟨hz.2, hT⟩
  have m1 := hM.prob (z.1, T)
  have m2 := hM.prob (z.2, T)
  have hp1 : ∀ t, Measurable fun x : SP => (Pre I S1 t).indicator (1 : SP → ℝ≥0∞) (stop t x) := fun t =>
    (measurable_one.indicator (measurableSet_Pre I hS1 t)).comp (measurable_stop t)
  have hp2 : ∀ t, Measurable fun x : SP => (Pre I S2 t).indicator (1 : SP → ℝ≥0∞) (stop t x) := fun t =>
    (measurable_one.indicator (measurableSet_Pre I hS2 t)).comp (measurable_stop t)
  have e : (∫⁻ x, (Cyl I S1).indicator (1 : SP → ℝ≥0∞) x ∂M (z.1, T)) *
      ∫⁻ x, (Cyl I S2).indicator (1 : SP → ℝ≥0∞) x ∂M (z.2, T) =
      ∑ t ∈ I, (Last I t).indicator (1 : ℝ → ℝ≥0∞) T *
        ((∫⁻ x, (Pre I S1 t).indicator (1 : SP → ℝ≥0∞) (stop t x) ∂M (z.1, T)) *
          ∫⁻ x, (Pre I S2 t).indicator (1 : SP → ℝ≥0∞) (stop t x) ∂M (z.2, T)) := by
    rw [← lintegral_prod_mul hc1.aemeasurable hc2.aemeasurable]
    have hs : ∀ᵐ q ∂(M (z.1, T)).prod (M (z.2, T)),
        (Cyl I S1).indicator (1 : SP → ℝ≥0∞) q.1 * (Cyl I S2).indicator (1 : SP → ℝ≥0∞) q.2 =
        ∑ t ∈ I, (Last I t).indicator (1 : ℝ → ℝ≥0∞) T *
          ((Pre I S1 t).indicator 1 (stop t q.1) * (Pre I S2 t).indicator 1 (stop t q.2)) := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae a1, Measure.quasiMeasurePreserving_snd.ae a2]
        with q c1 c2 using cyl_sum h0 S1 S2 hT c1 c2
    have hpp : ∀ t, Measurable fun q : SP × SP => (Pre I S1 t).indicator (1 : SP → ℝ≥0∞) (stop t q.1) *
        (Pre I S2 t).indicator (1 : SP → ℝ≥0∞) (stop t q.2) := fun t =>
      ((hp1 t).comp measurable_fst).mul ((hp2 t).comp measurable_snd)
    rw [lintegral_congr_ae hs, lintegral_finsetSum _ fun t _ => (hpp t).const_mul _]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [lintegral_const_mul _ (hpp t),
      lintegral_prod_mul (hp1 t).aemeasurable (hp2 t).aemeasurable]
  rw [e, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  by_cases hl : T ∈ Last I t
  · have c1 := b1 t ht hl.1 _ (measurable_one.indicator (measurableSet_Pre I hS1 t))
    have c2 := b2 t ht hl.1 _ (measurable_one.indicator (measurableSet_Pre I hS2 t))
    simp only [term, rB, ← c1, ← c2]
    ring
  · simp [term, hl]

end CriticalFK.P455
