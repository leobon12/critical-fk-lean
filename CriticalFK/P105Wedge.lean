import CriticalFK.P105Path
import MoT.S04L4D

/-! P105: the radial measure `radW a` seen from the first hit of zero is `a` times the first-hit
chart of drift `a`. The likelihood on the past turns `radW` into `radD`; there the bead
decomposition gives the first-hit chart of drift `-a`; a Cameron-Martin tilt turns it back. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology MoT MoT.Anc MoT.Pf.S24_N7
open scoped NNReal ENNReal Real

namespace CriticalFK.P105

/-- The first-hit chart of drift `-a`. -/
def dn (a : ℝ) : Measure C(ℝ, ℝ) := ((Lev.driftLaw 2 a 0).prod (Lev.condPosLaw 2 a)).map (S04B2.two 0)

/-- The first-hit chart of drift `a`. -/
abbrev up (a : ℝ) : Measure C(ℝ, ℝ) := S04L4.radF 2 a

instance (a : ℝ) : SFinite (dn a) := by unfold dn; infer_instance
instance (a : ℝ) : SFinite (up a) := by unfold up S04L4.radF; infer_instance

theorem meas_two0 : Measurable (S04B2.two 0) := (S04B2.continuous_two 0).measurable

/-- The integral over all shifts. -/
def orb (F : C(ℝ, ℝ) → ℝ≥0∞) (X : C(ℝ, ℝ)) : ℝ≥0∞ := ∫⁻ u, F (shiftC u X)

theorem meas_shiftP : Measurable fun p : C(ℝ, ℝ) × ℝ => shiftC p.2 p.1 := meas_shift2.comp measurable_swap

theorem meas_orb {F : C(ℝ, ℝ) → ℝ≥0∞} (hF : Measurable F) : Measurable (orb F) :=
  Measurable.lintegral_prod_right' (f := fun p : C(ℝ, ℝ) × ℝ => F (shiftC p.2 p.1)) (hF.comp meas_shiftP)

theorem orb_shift (F : C(ℝ, ℝ) → ℝ≥0∞) (X : C(ℝ, ℝ)) (s : ℝ) : orb F (shiftC s X) = orb F X := by
  unfold orb
  simp only [shiftC_shiftC]
  exact lintegral_add_right_eq_self (fun u => F (shiftC u X)) s

theorem lintegral_orb {μ : Measure C(ℝ, ℝ)} [SFinite μ] {F : C(ℝ, ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ X, F X ∂(μ.prod volume).map (fun p => shiftC p.2 p.1) = ∫⁻ X, orb F X ∂μ := by
  rw [lintegral_map hF meas_shiftP, lintegral_prod (fun p : C(ℝ, ℝ) × ℝ => F (shiftC p.2 p.1)) (hF.comp meas_shiftP).aemeasurable]; rfl

/-! ## The bead side -/

theorem map_firstDown {a : ℝ} (ha : 0 < a) : (twoSided.map fun b => toR (firstDown 2 a 0 b)) = dn a := by
  rw [dn, ← (S04B2.mp_fd 2 a).map_eq, Measure.map_map meas_two0 (S04B2.mp_fd 2 a).measurable]
  refine Measure.map_congr ?_
  filter_upwards [S04B2.ae_twoSided two_pos ha] with b hb using S04B2.toR_firstDown 0 hb.1 hb.2.2.1

def beadPath (a : ℝ) (q : TwoSided × ℝ) : C(ℝ, ℝ) := S04B2.two q.2 (S04B2.cp 2 a q.1.2.2, S04B2.cp 2 a q.1.2.1)

theorem meas_beadPath (a : ℝ) : Measurable (beadPath a) := by
  rw [ContinuousMap.measurable_iff_eval]
  intro x
  have h1 : Measurable fun q : TwoSided × ℝ => S04B2.cp 2 a q.1.2.2 x.toNNReal :=
    (continuous_eval_const x.toNNReal).measurable.comp ((S04B2.measurable_cp 2 a).comp (measurable_snd.comp (measurable_snd.comp measurable_fst)))
  have h2 : Measurable fun q : TwoSided × ℝ => S04B2.cp 2 a q.1.2.1 (-x).toNNReal :=
    (continuous_eval_const (-x).toNNReal).measurable.comp ((S04B2.measurable_cp 2 a).comp (measurable_fst.comp (measurable_snd.comp measurable_fst)))
  exact (measurable_snd.sub h1).sub h2

theorem ae_beadPath {a : ℝ} (ha : 0 < a) :
    (fun q : TwoSided × ℝ => toR fun x => q.2 + hat 2 a q.1 x) =ᵐ[twoSided.prod (maxInt 2 a)] beadPath a := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (S04B2.ae_twoSided (v := 2) two_pos ha)] with q hq
  have h : (fun x => q.2 + hat 2 a q.1 x) = beadPath a q := S04B2.exc_eq (b := q.1) (m := q.2) hq.2.2.1 hq.2.2.2
  rw [h, toR_coe]

theorem lintegral_radD {a : ℝ} (ha : 0 < a) {F : C(ℝ, ℝ) → ℝ≥0∞} (hF : Measurable F)
    (h0 : ∀ X : C(ℝ, ℝ), (∀ x, X x ≤ 0) → F X = 0) :
    ∫⁻ X, F X ∂radD a = ENNReal.ofReal a * ∫⁻ Y, orb F Y ∂dn a := by
  have hb := S03TWN.n7_bead a ha
  have e : (fun p : C(ℝ, ℝ) × ℝ => toR fun x => p.1 (x + p.2)) = fun p => shiftC p.2 p.1 :=
    funext fun p => toR_coe (shiftC p.2 p.1)
  have hB : beadRad a = (twoSided.prod (maxInt 2 a)).map (beadPath a) := Measure.map_congr (ae_beadPath ha)
  have : SFinite (beadRad a) := by rw [hB]; infer_instance
  rw [radD_eq ha, lintegral_smul_measure, hb, e, lintegral_orb hF, hB, lintegral_map (meas_orb hF) (meas_beadPath a), smul_eq_mul]
  congr 1
  have h1 : ∫⁻ q, orb F (beadPath a q) ∂twoSided.prod (maxInt 2 a)
      = ∫⁻ q in {q | (0:ℝ) ≤ q.2}, orb F (beadPath a q) ∂twoSided.prod (maxInt 2 a) := by
    rw [← lintegral_indicator (measurableSet_le measurable_const measurable_snd)]
    refine lintegral_congr_ae ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (S04B2.ae_twoSided (v := 2) two_pos ha)] with q hq
    by_cases hm : 0 ≤ q.2
    · rw [indicator_of_mem (show q ∈ {q : TwoSided × ℝ | (0:ℝ) ≤ q.2} from hm)]
    · rw [indicator_of_notMem (show q ∉ {q : TwoSided × ℝ | (0:ℝ) ≤ q.2} from hm)]
      have h : (fun x => q.2 + hat 2 a q.1 x) = beadPath a q := S04B2.exc_eq (b := q.1) (m := q.2) hq.2.2.1 hq.2.2.2
      unfold orb
      have : ∀ u, F (shiftC u (beadPath a q)) = 0 := fun u => h0 _ fun x => by
        show beadPath a q (x + u) ≤ 0
        rw [← h]
        have := hat_nonpos 2 a q.1 (x + u)
        push Not at hm
        dsimp only
        linarith
      simp only [this, lintegral_zero]
  have h2 : ∀ᵐ q ∂(twoSided.prod (maxInt 2 a)).restrict {q | (0:ℝ) ≤ q.2}, orb F (beadPath a q) = orb F (S04B2.ch 2 a 0 q) := by
    filter_upwards [S04B2.ae_first_hit two_pos ha 0, ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae (S04B2.ae_twoSided (v := 2) two_pos ha))] with q h hq
    have h' : S04B2.exc 2 a q = beadPath a q := S04B2.exc_eq (b := q.1) (m := q.2) hq.2.2.1 hq.2.2.2
    rw [← h.2.2.1, h', ← orb_shift F (beadPath a q) (firstTime (beadPath a q) 0)]
    congr 1
    rw [← toR_coe (shiftC _ _)]
    congr 1
    funext x
    show beadPath a q (x + _) = _
    rw [add_comm]
  rw [h1, lintegral_congr_ae h2, ← lintegral_map (meas_orb hF) (S04B2.measurable_ch 2 a 0)]
  have h3 := S04B2.map_ch two_pos ha 0
  rw [map_firstDown ha] at h3
  unfold S04B2.excM at h3
  rw [h3]
  simp

/-! ## Almost sure facts on the two charts -/

theorem ae_up {a : ℝ} (ha : 0 < a) : ∀ᵐ Y ∂up a, (∀ x ≤ 0, Y x ≤ 0) ∧ (∀ x < 0, Y x < 0) ∧ Y 0 = 0 ∧ (∃ x, 0 < Y x) := by
  filter_upwards [S04L4.ae_radF (v := 2) two_pos ha.le] with Y hY
  obtain ⟨h1, h2⟩ := hY
  set p := (S04L4.halves Y).1
  set r := (S04L4.halves Y).2
  have e : S04L4.halves Y = (p, r) := rfl
  rw [e] at h1
  have hn : ∀ x < 0, Y x < 0 := fun x hx => by
    rw [h1, S04L4.two_nonpos h2.p0 hx.le]
    have := h2.pos (-x).toNNReal (Real.toNNReal_pos.2 (by linarith))
    linarith
  have hz : Y 0 = 0 := by rw [h1, S04L4.two_nonneg h2.r0 le_rfl, Real.toNNReal_zero, h2.p0]
  refine ⟨fun x hx => ?_, hn, hz, ?_⟩
  · rcases hx.lt_or_eq with h | h
    · exact (hn x h).le
    · rw [h, hz]
  · obtain ⟨t, ht⟩ := h2.hit 1 zero_le_one
    exact ⟨t, by rw [h1, S04L4.two_coe h2.r0, ht]; exact one_pos⟩

theorem ae_dn {a : ℝ} (ha : 0 < a) : ∀ᵐ Y ∂dn a, ∀ x ≤ 0, Y x ≤ 0 := by
  have hm : MeasurableSet {Y : C(ℝ, ℝ) | ∀ x ≤ 0, Y x ≤ 0} := by
    have : {Y : C(ℝ, ℝ) | ∀ x ≤ 0, Y x ≤ 0} = ⋂ x : ℝ, ⋂ _ : x ≤ 0, {Y | Y x ≤ 0} := by ext; simp
    rw [this]
    exact (isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_le (continuous_eval_const x) continuous_const).measurableSet
  unfold dn
  rw [ae_map_iff meas_two0.aemeasurable hm]
  filter_upwards [S04L4.ae_Gd (v := 2) two_pos ha.le] with q h2 x hx
  rw [S04B2.two_left h2.p0 hx]
  rcases eq_or_ne (-x).toNNReal 0 with h | h
  · rw [h, h2.r0]; simp
  · have := h2.pos _ (pos_iff_ne_zero.2 h); linarith

/-! ## The tilt -/

theorem tilt {a s : ℝ} (hs : 0 ≤ s) {G : C(ℝ, ℝ) → ℝ≥0∞} (hG : Measurable G) (hst : ∀ X, G (stop s X) = G X) (ha : 0 < a) :
    ∫⁻ X, ENNReal.ofReal (Real.exp (a * X s)) * G X ∂dn a = ∫⁻ X, G X ∂up a := by
  set S := s.toNNReal with hS
  have hSs : (S : ℝ) = s := Real.coe_toNNReal s hs
  have hr : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  have me : Measurable fun X : C(ℝ, ℝ) => ENNReal.ofReal (Real.exp (a * X s)) * G X :=
    (((meas_ev s).const_mul _).exp.ennreal_ofReal).mul hG
  have m2 : Measurable S04L4.two := S04L4.measurable_two
  have hneg : MeasurePreserving (fun w : HalfPath => S04L1.lin 2 a 0 (-w)) MoT.wiener (Lev.driftLaw 2 a 0) :=
    MeasurePreserving.comp ⟨S04L1.measurable_lin_right 2 a 0, (S04L1.driftLaw_eq 2 a 0).symm⟩ S04B2.mp_neg
  have hpos : MeasurePreserving (S04L1.lin 2 a 0) MoT.wiener (S04L4.Dl 2 a) :=
    ⟨S04L1.measurable_lin_right 2 a 0, by rw [S04L1.wiener_eq]; exact (S04L1.driftLaw_eq 2 a 0).symm⟩
  unfold dn up S04L4.radF
  rw [lintegral_map me meas_two0, lintegral_map hG m2,
    lintegral_prod_symm (fun q => ENNReal.ofReal (Real.exp (a * S04B2.two 0 q s)) * G (S04B2.two 0 q)) (me.comp meas_two0).aemeasurable,
    lintegral_prod_symm (fun q => G (S04L4.two q)) (hG.comp m2).aemeasurable]
  have hr0 : ∀ᵐ r ∂Lev.condPosLaw 2 a, (r : HalfPath) 0 = 0 := by
    filter_upwards [S04L2.ae_condPosLaw (v := 2) two_pos ha.le] with r h using h.1
  refine lintegral_congr_ae ?_
  filter_upwards [hr0] with r hr0
  have q1 : Measurable fun w : HalfPath => S04B2.two 0 (S04L1.lin 2 a 0 (-w), r) :=
    meas_two0.comp (hneg.measurable.prodMk measurable_const)
  rw [← hneg.map_eq, lintegral_map (f := fun x => ENNReal.ofReal (Real.exp (a * S04B2.two 0 (x, r) s)) * G (S04B2.two 0 (x, r)))
    (me.comp (meas_two0.comp measurable_prodMk_right)) hneg.measurable]
  conv_rhs => rw [← hpos.map_eq, lintegral_map (f := fun x => G (S04L4.two (x, r)))
    (hG.comp (m2.comp measurable_prodMk_right)) hpos.measurable]
  have e1 : ∀ᵐ w ∂MoT.wiener, ENNReal.ofReal (Real.exp (a * S04B2.two 0 (S04L1.lin 2 a 0 (-w), r) s)) = dens (√2 * a) S w := by
    refine ae_of_all _ fun w => ?_
    rw [S04B2.two_right (r := 0) hr0 hs]
    unfold dens
    congr 2
    show a * (0 - (0 + √2 * -w S + a * (S : ℝ))) = √2 * a * w S - (√2 * a) ^ 2 * S / 2
    linear_combination (a ^ 2 * S / 2) * hr
  have e2 : ∫⁻ w, ENNReal.ofReal (Real.exp (a * S04B2.two 0 (S04L1.lin 2 a 0 (-w), r) s)) * G (S04B2.two 0 (S04L1.lin 2 a 0 (-w), r)) ∂MoT.wiener
      = ∫⁻ w, G (S04B2.two 0 (S04L1.lin 2 a 0 (-w), r)) ∂MoT.wiener.withDensity (dens (√2 * a) S) := by
    refine Eq.trans ?_ (lintegral_withDensity_eq_lintegral_mul _ (meas_dens _ _) (hG.comp q1)).symm
    refine lintegral_congr_ae ?_
    filter_upwards [e1] with w hw
    rw [hw]; rfl
  refine Eq.trans e2 ?_
  rw [wiener_tilt]
  refine Eq.trans (lintegral_map (hG.comp q1) (meas_addDrift _ _)) ?_
  refine lintegral_congr fun w => ?_
  show G (S04B2.two 0 (S04L1.lin 2 a 0 (-(addDrift (√2 * a) S w)), r)) = G (S04L4.two (S04L1.lin 2 a 0 w, r))
  rw [← hst, ← hst (S04L4.two _)]
  congr 1
  ext t
  show 0 - (0 + √2 * -(w (min t s).toNNReal + √2 * a * min ((min t s).toNNReal : ℝ) S) + a * ((min t s).toNNReal : ℝ)) - r (-(min t s)).toNNReal
    = (0 + √2 * w (min t s).toNNReal + a * ((min t s).toNNReal : ℝ)) - r (-(min t s)).toNNReal
  have : min ((min t s).toNNReal : ℝ) (S : ℝ) = ((min t s).toNNReal : ℝ) :=
    min_eq_left (NNReal.coe_le_coe.2 (Real.toNNReal_le_toNNReal (min_le_right t s)))
  rw [this]
  linear_combination (a * ((min t s).toNNReal : ℝ)) * hr

/-! ## Functionals of the past -/

theorem past_eq {a : ℝ} (ha : 0 < a) (v : ℝ) {G : C(ℝ, ℝ) → ℝ≥0∞} (hG : Measurable G) (hs : ∀ X, G (stop v X) = G X)
    (h0 : ∀ X : C(ℝ, ℝ), (∀ x ≤ v, X x ≤ 0) → G X = 0) :
    ∫⁻ X, G X ∂radW a = ENNReal.ofReal a * ∫⁻ Y, orb G Y ∂up a := by
  have me : Measurable fun X : C(ℝ, ℝ) => ENNReal.ofReal (Real.exp (a * X v)) * G X :=
    (((meas_ev v).const_mul _).exp.ennreal_ofReal).mul hG
  rw [lintegral_past' ha v hG hs, lintegral_radD ha me fun X hX => by rw [h0 X fun x _ => hX x, mul_zero]]
  congr 1
  unfold orb
  rw [lintegral_lintegral_swap (f := fun Y u => ENNReal.ofReal (Real.exp (a * shiftC u Y v)) * G (shiftC u Y)) (me.comp meas_shiftP).aemeasurable,
    lintegral_lintegral_swap (f := fun Y u => G (shiftC u Y)) (hG.comp meas_shiftP).aemeasurable]
  refine lintegral_congr fun u => ?_
  rcases lt_or_ge (v + u) 0 with h | h
  · have z : ∀ Y : C(ℝ, ℝ), (∀ x ≤ 0, Y x ≤ 0) → G (shiftC u Y) = 0 := fun Y hY =>
      h0 _ fun x hx => hY (x + u) (by linarith)
    have z1 : ∫⁻ Y, ENNReal.ofReal (Real.exp (a * shiftC u Y v)) * G (shiftC u Y) ∂dn a = 0 := by
      rw [← lintegral_zero (μ := dn a)]
      refine lintegral_congr_ae ?_
      filter_upwards [ae_dn ha] with Y hY
      rw [z Y hY, mul_zero]
    have z2 : ∫⁻ Y, G (shiftC u Y) ∂up a = 0 := by
      rw [← lintegral_zero (μ := up a)]
      refine lintegral_congr_ae ?_
      filter_upwards [ae_up ha] with Y hY using z Y hY.1
    rw [z1, z2]
  · have := tilt (a := a) h (G := fun Y => G (shiftC u Y)) (hG.comp (meas_shiftC u)) (fun X => by
      rw [← hs, ← hs (shiftC u X)]
      congr 1
      ext t
      show X (min (min t v + u) (v + u)) = X (min t v + u)
      rw [min_eq_left (by linarith [min_le_right t v])]) ha
    exact this

/-! ## All functionals -/

/-- Events of the past of a finite time. -/
def cyl : Set (Set C(ℝ, ℝ)) := {A | MeasurableSet A ∧ ∃ v : ℝ, stop v ⁻¹' A = A}

theorem cyl_mono {A : Set C(ℝ, ℝ)} {v u : ℝ} (h : stop v ⁻¹' A = A) (hv : v ≤ u) : stop u ⁻¹' A = A := by
  ext X
  rw [mem_preimage]
  conv_lhs => rw [← h]
  conv_rhs => rw [← h]
  rw [mem_preimage, mem_preimage, stop_stop hv]

theorem cyl_pi : IsPiSystem cyl := by
  rintro A ⟨hA, v, hv⟩ B ⟨hB, u, hu⟩ -
  refine ⟨hA.inter hB, max v u, ?_⟩
  rw [preimage_inter, cyl_mono hv (le_max_left _ _), cyl_mono hu (le_max_right _ _)]

theorem cyl_gen : (inferInstance : MeasurableSpace C(ℝ, ℝ)) = MeasurableSpace.generateFrom cyl := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun A hA => hA.1)
  have h := ContinuousMap.borel_eq_iSup_comap_eval (X := ℝ) (Y := ℝ)
  rw [BorelSpace.measurable_eq (α := C(ℝ, ℝ)), h]
  refine iSup_le fun t => ?_
  rintro _ ⟨B, hB, rfl⟩
  rw [← BorelSpace.measurable_eq (α := ℝ)] at hB
  refine MeasurableSpace.measurableSet_generateFrom ⟨meas_ev t hB, t, ?_⟩
  ext X
  show X (min t t) ∈ B ↔ X t ∈ B
  rw [min_self]

/-- The exhausting events. -/
def exh (n : ℕ) : Set C(ℝ, ℝ) := {X | (∃ q : ℚ, (q : ℝ) ≤ n ∧ 0 < X q) ∧ |X 0| ≤ n}

theorem exh_cyl (n : ℕ) : stop n ⁻¹' exh n = exh n := by
  ext X
  show ((∃ q : ℚ, (q : ℝ) ≤ n ∧ 0 < X (min q n)) ∧ |X (min 0 n)| ≤ n) ↔ _
  rw [min_eq_left (Nat.cast_nonneg n)]
  refine and_congr (exists_congr fun q => and_congr_right fun h => ?_) Iff.rfl
  rw [min_eq_left h]

theorem exh_meas (n : ℕ) : MeasurableSet (exh n) := by
  have : exh n = (⋃ q : ℚ, ⋃ _ : (q : ℝ) ≤ n, {X : C(ℝ, ℝ) | 0 < X q}) ∩ {X | |X 0| ≤ n} := by ext X; simp [exh]
  rw [this]
  exact (MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ => measurableSet_lt measurable_const (meas_ev _)).inter
    (measurableSet_le (continuous_abs.measurable.comp (meas_ev 0)) measurable_const)

theorem mem_exh {X : C(ℝ, ℝ)} (h : ∃ x, 0 < X x) : X ∈ ⋃ n, exh n := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨q, hq⟩ := Rat.isDenseEmbedding_coe_real.dense.exists_mem_open (isOpen_lt continuous_const X.continuous) ⟨x, hx⟩
  obtain ⟨n, hn⟩ := exists_nat_ge (max (q : ℝ) |X 0|)
  exact mem_iUnion.2 ⟨n, ⟨q, (le_max_left _ _).trans hn, hq⟩, (le_max_right _ _).trans hn⟩

theorem radW_exh (a : ℝ) (n : ℕ) : radW a (exh n) < ∞ := by
  have h1 : radW a (exh n) ≤ radW a {X | |X 0| ≤ n} := measure_mono fun X hX => hX.2
  refine h1.trans_lt ?_
  have hm : MeasurableSet {X : C(ℝ, ℝ) | |X 0| ≤ n} :=
    measurableSet_le (continuous_abs.measurable.comp (meas_ev 0)) measurable_const
  rw [radW, Measure.map_apply (meas_chi _) hm]
  have h2 : (volume.prod muW) (chi (lin a) ⁻¹' {X | |X 0| ≤ n}) = (volume.prod muW) (Icc (-(n:ℝ)) n ×ˢ univ) := by
    refine measure_congr ?_
    filter_upwards [ae_chi_zero volume (lin a) (by simp [lin])] with p hp
    refine propext ?_
    show |chi (lin a) p 0| ≤ n ↔ p ∈ Icc (-(n:ℝ)) n ×ˢ univ
    rw [hp]; simp [abs_le]
  rw [h2, Measure.prod_prod, measure_univ, mul_one, Real.volume_Icc]
  exact ENNReal.ofReal_lt_top

theorem radW_hits {a : ℝ} (ha : 0 < a) : ∀ᵐ X ∂radW a, ∃ x, 0 < X x := by
  have hm : MeasurableSet {X : C(ℝ, ℝ) | ∃ x, 0 < X x} := by
    have : {X : C(ℝ, ℝ) | ∃ x, 0 < X x} = ⋃ x : ℝ, {X | 0 < X x} := by ext; simp
    rw [this]
    exact (isOpen_iUnion fun x => isOpen_lt continuous_const (continuous_eval_const x)).measurableSet
  have h0 : ∀ᵐ w ∂muW, ∀ c : ℝ, ∃ t : ℝ≥0, c < √2 * w t + a * t := by
    have hm' : MeasurableSet {w : C(ℝ, ℝ) | ∀ c : ℝ, ∃ t : ℝ≥0, c < √2 * w t + a * t} := by
      have : {w : C(ℝ, ℝ) | ∀ c : ℝ, ∃ t : ℝ≥0, c < √2 * w t + a * t}
          = ⋂ n : ℕ, ⋃ t : ℝ≥0, {w | (n:ℝ) < √2 * w t + a * t} := by
        ext w
        simp only [mem_ofPred_eq, mem_iInter, mem_iUnion]
        refine ⟨fun h n => h n, fun h c => ?_⟩
        obtain ⟨n, hn⟩ := exists_nat_ge c
        obtain ⟨t, ht⟩ := h n
        exact ⟨t, hn.trans_lt ht⟩
      rw [this]
      refine MeasurableSet.iInter fun n => (isOpen_iUnion fun t : ℝ≥0 => ?_).measurableSet
      have hc : Continuous fun w : C(ℝ, ℝ) => √2 * w (t:ℝ) + a * t := ((continuous_eval_const (t:ℝ)).const_smul √2).add continuous_const
      exact isOpen_lt continuous_const hc
    unfold muW
    rw [ae_map_iff meas_gc.aemeasurable hm']
    have hg : ∀ᵐ z ∂W2, S04L3.Good (S04L1.lin 2 a 0 z.1) := by
      unfold W2
      refine (measurePreserving_fst (μ := MoT.wiener) (ν := MoT.wiener)).quasiMeasurePreserving.ae (p := fun w => S04L3.Good (S04L1.lin 2 a 0 w)) ?_
      rw [S04L1.wiener_eq]
      exact S04L3.ae_good 2 ha
    filter_upwards [W2_eq, hg] with z hz g c
    obtain ⟨t, ht⟩ := (g.top.eventually_gt_atTop c).exists
    refine ⟨t, ?_⟩
    rw [gc_apply hz]
    unfold val
    rw [ite_eq_left t.coe_nonneg, Real.toNNReal_coe]
    have : c < 0 + √2 * z.1 t + a * (t:ℝ) := ht
    linarith
  unfold radW
  rw [ae_map_iff (meas_chi _).aemeasurable hm]
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := volume) (ν := muW)).ae h0] with p hp
  obtain ⟨t, ht⟩ := hp (-p.1)
  exact ⟨t, by show 0 < p.1 + √2 * p.2 t + a * t; linarith⟩

/-- **The first-hit disintegration.** -/
theorem radW_eq {a : ℝ} (ha : 0 < a) :
    radW a = ENNReal.ofReal a • ((up a).prod volume).map fun p => shiftC p.2 p.1 := by
  set M := ENNReal.ofReal a • ((up a).prod volume).map fun p => shiftC p.2 p.1 with hM
  have hgood : ∀ A ∈ cyl, ∀ n, radW a (A ∩ exh n) = M (A ∩ exh n) := by
    rintro A ⟨hA, v, hv⟩ n
    have hB := hA.inter (exh_meas n)
    have hst : stop (max v n) ⁻¹' (A ∩ exh n) = A ∩ exh n := by
      rw [preimage_inter, cyl_mono hv (le_max_left _ _), cyl_mono (exh_cyl n) (le_max_right _ _)]
    have hm1 : Measurable ((A ∩ exh n).indicator (1 : C(ℝ, ℝ) → ℝ≥0∞)) := measurable_one.indicator hB
    have h := past_eq ha (max v n) (G := (A ∩ exh n).indicator 1) hm1 (fun X => by
        have : stop (max v n) X ∈ A ∩ exh n ↔ X ∈ A ∩ exh n := by
          show X ∈ stop (max v n) ⁻¹' (A ∩ exh n) ↔ _
          rw [hst]
        by_cases hX : X ∈ A ∩ exh n
        · rw [indicator_of_mem hX, indicator_of_mem (this.2 hX)]; rfl
        · rw [indicator_of_notMem hX, indicator_of_notMem fun h => hX (this.1 h)]) fun X hX => by
        refine indicator_of_notMem ?_ _
        rintro ⟨-, ⟨q, hq, hq'⟩, -⟩
        exact absurd (hX q (hq.trans (le_max_right _ _))) (not_le.2 hq')
    rw [lintegral_indicator_one hB, ← lintegral_orb hm1, lintegral_indicator_one hB] at h
    exact h
  have hres : ∀ n, (radW a).restrict (exh n) = M.restrict (exh n) := by
    intro n
    have huniv : (univ : Set C(ℝ, ℝ)) ∈ cyl := ⟨MeasurableSet.univ, 0, rfl⟩
    have : IsFiniteMeasure ((radW a).restrict (exh n)) := ⟨by rw [Measure.restrict_apply_univ]; exact radW_exh a n⟩
    refine ext_of_generate_finite cyl cyl_gen cyl_pi (fun A hA => ?_) ?_
    · rw [Measure.restrict_apply hA.1, Measure.restrict_apply hA.1, hgood A hA n]
    · rw [Measure.restrict_apply MeasurableSet.univ, Measure.restrict_apply MeasurableSet.univ, hgood _ huniv n]
  have hU : MeasurableSet (⋃ n, exh n) := MeasurableSet.iUnion exh_meas
  have hW : ∀ᵐ X ∂radW a, X ∈ ⋃ n, exh n := (radW_hits ha).mono fun X h => mem_exh h
  have hM' : ∀ᵐ X ∂M, X ∈ ⋃ n, exh n := by
    refine Measure.ae_smul_measure ?_ _
    refine (ae_map_iff (p := fun X => X ∈ ⋃ n, exh n) meas_shiftP.aemeasurable hU).2 ?_
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := up a) (ν := volume)).ae (ae_up ha)] with p hp
    obtain ⟨x, hx⟩ := hp.2.2.2
    exact mem_exh ⟨x - p.2, by show 0 < p.1 (x - p.2 + p.2); rwa [sub_add_cancel]⟩
  rw [← Measure.restrict_eq_self_of_ae_mem hW, ← Measure.restrict_eq_self_of_ae_mem hM']
  exact Measure.restrict_iUnion_congr.2 hres

end CriticalFK.P105
