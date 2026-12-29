import CriticalFK.P227Sampled
import CriticalFK.P91Circle
import IGBlueprint.Lib.N79_1FedPckScl
import IGBlueprint.Lib.N78_Mae
import IGBlueprint.Lib.N34_4OfChordMeas

/-! The path to a target close to the source stays close to the boundary: in the half
plane a compact set of the disk shrinks to one real point, and the scale invariant
path misses it. So no interior arc is used by all targets near one side of the source. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint IGBlueprint.Lib
open scoped ENNReal Classical
namespace CriticalFK.P227
open S11

def realBall (a r : ℝ) : Set Sph := pt '' Metric.closedBall (a : ℂ) r

theorem realBall_closed (a r : ℝ) : IsClosed (realBall a r) :=
  ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed

def hits (S : Set Sph) : Set Curve := {c | ¬ Disjoint c.trace S}

theorem measurable_hits {S : Set Sph} (hS : IsClosed S) : MeasurableSet (hits S) :=
  (N19_1Rep.meas_miss hS).compl

theorem hits_mono {S T : Set Sph} (h : S ⊆ T) : hits S ⊆ hits T :=
  fun _ hc hd => hc (hd.mono_right h)

theorem hit_small {a : ℝ} (ha : a ≠ 0) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ η > 0, chordal 4 lineWord (hits (realBall a η)) < ε := by
  have hP : IsProbabilityMeasure (chordal 4 lineWord) :=
    StageLaw.isProbabilityMeasure_chordal (by norm_num) lineWord_legal.1
  let A : ℕ → Set Curve := fun n => hits (realBall a (1 / ((n : ℝ) + 1)))
  have hA : Antitone A := fun n m h => hits_mono (image_mono (Metric.closedBall_subset_closedBall
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right h 1))))
  have ht := tendsto_measure_iInter_atTop (μ := chordal 4 lineWord)
    (fun n => (measurable_hits (realBall_closed a _)).nullMeasurableSet) hA ⟨0, measure_ne_top _ _⟩
  have h0 : chordal 4 lineWord (⋂ n, A n) = 0 := by
    refine measure_eq_zero_iff_ae_notMem.2 ((ae_miss ha).mono fun c hc hh => ?_)
    have hO : IsOpen (pt ⁻¹' c.traceᶜ) :=
      (N9_8.isClosed_trace c).isOpen_compl.preimage OnePoint.continuous_coe
    obtain ⟨δ, hδ, hs⟩ := Metric.isOpen_iff.1 hO (a : ℂ) hc
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
    refine mem_iInter.1 hh n (disjoint_left.2 ?_)
    rintro _ h1 ⟨z, hz, rfl⟩
    exact hs (Metric.closedBall_subset_ball hn hz) h1
  rw [h0] at ht
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  exact ⟨_, by positivity, hn⟩

theorem hit_scale {a r l : ℝ} (hl : 0 < l) :
    chordal 4 lineWord (hits (realBall (l * a) (l * r))) =
      chordal 4 lineWord (hits (realBall a r)) := by
  have hw : N61_1.wdil l lineWord = lineWord := by
    simp [N61_1.wdil, lineWord, Word.adjacent]
  have h1 : chordal 4 lineWord = (chordal 4 lineWord).map fun c => c.map (dilation l) := by
    rw [← N61_1.chordal_wdil' (by norm_num) lineWord_legal.1 hl, hw]
  conv_lhs => rw [h1]
  rw [Measure.map_apply (N61_1.measurable_cmap (N61_1.continuous_dilation hl.ne'))
    (measurable_hits (realBall_closed _ _))]
  congr 1
  ext c
  have ht : (c.map (dilation l)).trace = dilation l '' c.trace :=
    N62_6Fin.trace_map' (N61_1.continuous_dilation hl.ne').continuousOn
  have hd : ∀ z : ℂ, dilation l (pt z) = pt (l * z) := fun z => rfl
  have hp : dilation l pole = pole := rfl
  show ¬ Disjoint _ _ ↔ ¬ Disjoint _ _
  rw [not_iff_not, ht, disjoint_left, disjoint_left]
  have hb : ∀ z : ℂ, (l : ℂ) * z ∈ Metric.closedBall ((l * a : ℝ) : ℂ) (l * r) ↔
      z ∈ Metric.closedBall (a : ℂ) r := fun z => by
    rw [Metric.mem_closedBall, Metric.mem_closedBall, dist_eq_norm, dist_eq_norm,
      show (l : ℂ) * z - ((l * a : ℝ) : ℂ) = l * (z - a) by push_cast; ring, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg hl.le, mul_le_mul_iff_right₀ hl]
  constructor
  · rintro h _ hq ⟨z, hz, rfl⟩
    exact h ⟨_, hq, rfl⟩ ⟨_, (hb z).2 hz, (hd z).symm⟩
  · rintro h _ ⟨q, hq, rfl⟩ ⟨w, hw, he⟩
    induction q using OnePoint.rec with
    | infty => exact OnePoint.coe_ne_infty w (he.trans hp)
    | coe z =>
      have h1 : w = l * z := OnePoint.coe_injective (he.trans (hd z))
      exact h hq ⟨z, (hb z).1 (h1 ▸ hw), rfl⟩

/-- The side of the source on which the picture of a compact set lies. -/
def nearSign (x y : ℂ) : ℝ := if (chordShift x y).re ≤ 0 then 1 else -1

theorem nearSign_cases (x y : ℂ) : nearSign x y = 1 ∨ nearSign x y = -1 := by
  unfold nearSign; split_ifs <;> simp

/-- **A compact part of the disk is seen near one real point.** -/
theorem near_ball {x y : ℂ} (h : Ends (x, y)) {r : ℝ} (hr : r < 1) {q : Sph}
    (hq : q ∈ closure half) {u : ℂ} (hu : ‖u‖ ≤ r) (he : discChord x y q = pt u) :
    q ∈ realBall (‖x - y‖ * nearSign x y) (‖x - y‖ * (‖x - y‖ * (1 + 1 / (1 - r)))) := by
  obtain ⟨h1, h2, h3⟩ : ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ x ≠ y := h
  have hy1 : 1 - r ≤ ‖u - y‖ := by
    have := norm_sub_norm_le y u
    rw [norm_sub_rev] at this
    have hh2 : ‖y‖ = 1 := h2
    linarith
  have hr0 : 0 < 1 - r := sub_pos.2 hr
  have huy : u - y ≠ 0 := norm_pos_iff.1 (hr0.trans_le hy1)
  set τ := chordShift x y with hτ
  set ρ := ‖x - y‖ with hρ
  have hρ0 : 0 < ρ := norm_pos_iff.2 (sub_ne_zero.2 h3)
  have hxx : x * (starRingEnd ℂ) x = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, show ‖x‖ = 1 from h1]; norm_num
  have hyy : y * (starRingEnd ℂ) y = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, show ‖y‖ = 1 from h2]; norm_num
  have hτn : ‖τ‖ = ρ := by
    rw [hτ, chordShift, norm_mul, Complex.norm_I, one_mul,
      show 1 - y * (starRingEnd ℂ) x = (x - y) * (starRingEnd ℂ) x by rw [sub_mul, hxx],
      norm_mul, RCLike.norm_conj, show ‖x‖ = 1 from h1, mul_one]
  have hτi : τ.im = ρ ^ 2 / 2 := by
    have e1 := congrArg Complex.re hxx
    have e2 := congrArg Complex.re hyy
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.one_re] at e1 e2
    rw [hρ, ← Complex.normSq_eq_norm_sq, hτ]
    simp only [chordShift, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.one_re, Complex.mul_re, Complex.conj_re,
      Complex.conj_im]
    linarith
  have hc : ‖-τ - ((ρ * nearSign x y : ℝ) : ℂ)‖ ≤ ρ ^ 2 := by
    have h5 := Complex.norm_le_abs_re_add_abs_im τ
    have h6 := Complex.abs_re_le_norm τ
    rw [hτn] at h5 h6
    have h7 : |τ.im| = ρ ^ 2 / 2 := by rw [hτi, abs_of_nonneg (by positivity)]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have hre : |(-τ - ((ρ * nearSign x y : ℝ) : ℂ)).re| = ρ - |τ.re| := by
      simp only [Complex.sub_re, Complex.neg_re, Complex.ofReal_re]
      unfold nearSign
      rw [← hτ]
      split_ifs with h0
      · rw [abs_of_nonpos h0] at h6 ⊢
        rw [mul_one, abs_of_nonpos (by linarith)]; ring
      · rw [abs_of_pos (not_le.1 h0)] at h6 ⊢
        rw [abs_of_nonneg (by linarith)]; ring
    have him : |(-τ - ((ρ * nearSign x y : ℝ) : ℂ)).im| = ρ ^ 2 / 2 := by
      simp only [Complex.sub_im, Complex.neg_im, Complex.ofReal_im, sub_zero, abs_neg, h7]
    rw [hre, him]; linarith
  induction q using OnePoint.rec with
  | infty =>
    exfalso
    have h8 : y = u := OnePoint.coe_injective ((discChord_pole x y).symm.trans he)
    exact huy (sub_eq_zero.2 h8.symm)
  | coe z =>
    have hz : 0 ≤ z.im := N6_3Fin.closure_half_coe hq
    have hs := shift_ne h1 h2 h3 hz
    replace he : discChord x y (pt z) = pt u := he
    rw [discChord_pt hs] at he
    have h8 : y + (x - y) * τ / (z + τ) = u := OnePoint.coe_injective he
    have h9 : z + τ = (x - y) * τ / (u - y) := by
      rw [eq_div_iff huy, ← h8, add_sub_cancel_left, mul_div_cancel₀ _ hs]
    refine ⟨z, ?_, rfl⟩
    rw [mem_closedBall_iff_norm]
    have h10 : z - ((ρ * nearSign x y : ℝ) : ℂ) =
        (x - y) * τ / (u - y) + (-τ - ((ρ * nearSign x y : ℝ) : ℂ)) := by rw [← h9]; ring
    rw [h10]
    refine (norm_add_le _ _).trans ?_
    have h11 : ‖(x - y) * τ / (u - y)‖ ≤ ρ ^ 2 / (1 - r) := by
      rw [norm_div, norm_mul, hτn, ← hρ, ← sq]
      exact div_le_div_of_nonneg_left (by positivity) hr0 hy1
    calc _ ≤ ρ ^ 2 / (1 - r) + ρ ^ 2 := add_le_add h11 hc
      _ = ρ * (ρ * (1 + 1 / (1 - r))) := by ring

/-- For some targets close to the source, on the side of large turn, the path misses a
given compact part of the disk. -/
def NearMiss (e : CallerEndpoints) (h : Fld dWin) : Prop :=
  ∀ m : ℕ, ∃ k, 1 - 1 / ((m : ℝ) + 2) < S04.turn e.1 (e.2 k) ∧
    Disjoint (fan0 e h k).trace (pt '' Metric.closedBall 0 (1 - 1 / ((m : ℝ) + 2)))

/-- A measurable event which contains the bad one for the target k. -/
def nearHit (r : ℝ) (k : ℕ) : Set (CallerEndpoints × Fld dWin) :=
  {w | ∃ q : ℚ, (halfPath (w.2, (w.1.1, w.1.2 k))).run q ≠ pole ∧
    ‖value ((halfPath (w.2, (w.1.1, w.1.2 k))).run q) -
      ((‖w.1.1 - w.1.2 k‖ * nearSign w.1.1 (w.1.2 k) : ℝ) : ℂ)‖ <
        ‖w.1.1 - w.1.2 k‖ * (‖w.1.1 - w.1.2 k‖ * (1 + 1 / (1 - r)) * 2)}

theorem measurable_nearHit (r : ℝ) (k : ℕ) : MeasurableSet (nearHit r k) := by
  have h1 : Measurable fun w : CallerEndpoints × Fld dWin => w.1.1 := measurable_fst.fst
  have h2 : Measurable fun w : CallerEndpoints × Fld dWin => w.1.2 k :=
    (measurable_pi_apply k).comp measurable_fst.snd
  have hp : Measurable fun w : CallerEndpoints × Fld dWin => halfPath (w.2, (w.1.1, w.1.2 k)) :=
    measurable_halfPath.comp (measurable_snd.prodMk (h1.prodMk h2))
  have hs : Measurable fun w : CallerEndpoints × Fld dWin => nearSign w.1.1 (w.1.2 k) := by
    unfold nearSign chordShift
    refine Measurable.ite (measurableSet_le (Complex.measurable_re.comp
      (measurable_const.mul (measurable_const.sub (h2.mul
        (Complex.continuous_conj.measurable.comp h1))))) measurable_const)
      measurable_const measurable_const
  have hn := (h1.sub h2).norm
  unfold nearHit
  simp only [ofPred_exists]
  refine MeasurableSet.iUnion fun q => ?_
  have hr := (N1_1.measurable_run (q : ℝ)).comp hp
  refine (hr (measurableSet_singleton pole)).compl.inter ?_
  exact measurableSet_lt ((N34_4.OfChordMeas.measurable_value.comp hr).sub
    (Complex.measurable_ofReal.comp (hn.mul hs))).norm
    (hn.mul ((hn.mul measurable_const).mul measurable_const))

theorem nearHit_of_meets {e : CallerEndpoints} {h : Fld dWin} {k : ℕ} (hE : Ends (e.1, e.2 k))
    (hc : halfChord (halfPath (h, (e.1, e.2 k)))) (hs : (halfPath (h, (e.1, e.2 k))).Simple)
    {r : ℝ} (hr : r < 1)
    (hm : ¬ Disjoint (fan0 e h k).trace (pt '' Metric.closedBall 0 r)) :
    (e, h) ∈ nearHit r k := by
  obtain ⟨_, h1, ⟨u, hu, rfl⟩⟩ := not_disjoint_iff.1 hm
  unfold fan0 at h1
  rw [branch_eq hE, (image_chord hE hs hc).2.2.2.2] at h1
  obtain ⟨q, hq, he⟩ := h1
  obtain ⟨z, hz, rfl⟩ := near_ball hE hr (hc.2.2 hq) (mem_closedBall_zero_iff.1 hu) he
  set ρ := ‖e.1 - e.2 k‖ with hρ
  have hρ0 : 0 < ρ := norm_pos_iff.2 (sub_ne_zero.2 hE.2.2)
  have hr0 : 0 < 1 - r := sub_pos.2 hr
  have hpos : 0 < ρ * (ρ * (1 + 1 / (1 - r))) := by positivity
  let O : Set Sph := pt '' Metric.ball ((ρ * nearSign e.1 (e.2 k) : ℝ) : ℂ)
    (ρ * (ρ * (1 + 1 / (1 - r)) * 2))
  have hO : IsOpen O := OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
  obtain ⟨t, ht, hte⟩ := hq
  have hzO : pt z ∈ O := ⟨z, Metric.mem_ball.2 (lt_of_le_of_lt (Metric.mem_closedBall.1 hz)
    (by linarith)), rfl⟩
  have hopen := hO.preimage (N17_2Window.continuous_run (halfPath (h, (e.1, e.2 k))))
  obtain ⟨a, hx⟩ := Rat.denseRange_cast.exists_mem_open hopen
    ⟨t, show _ ∈ O by rw [hte]; exact hzO⟩
  obtain ⟨v, hv, hve⟩ := hx
  refine ⟨a, ?_, ?_⟩
  · show (halfPath (h, (e.1, e.2 k))).run a ≠ pole
    rw [← hve]; exact OnePoint.coe_ne_infty v
  · show ‖value ((halfPath (h, (e.1, e.2 k))).run a) - _‖ < _
    rw [← hve]
    exact mem_ball_iff_norm.1 hv

theorem halfPath_map (p : ℂ × ℂ) :
    (gffLaw dWin (fun _ => 0)).map (fun h => halfPath (h, p)) = chordal 4 lineWord := by
  have hm : Measurable fun h : Fld dWin => halfRead (h, p) :=
    measurable_halfRead.comp (measurable_id.prodMk measurable_const)
  have h1 : (gffLaw dWin (fun _ => 0)).map (fun h => halfRead (h, p)) = lineWord.field 4 := by
    rw [lineWord_field, ← map_pullAdd (chartOf_conf p) disc_admissible]; rfl
  rw [← N78_Mae.graph_law (by norm_num : (0 : ℝ) < 4) lineWord_legal.1, ← h1,
    Measure.map_map (N7_4Fin.meas_graph (by norm_num : (0 : ℝ) < 4) lineWord_legal.1) hm]
  rfl

/-- The probability of the event for fixed ends. -/
theorem prob_nearHit {e : CallerEndpoints} {k : ℕ} (hE : Ends (e.1, e.2 k)) {r : ℝ} :
    gffLaw dWin (fun _ => 0) (Prod.mk e ⁻¹' nearHit r k) ≤
      chordal 4 lineWord (hits (realBall (nearSign e.1 (e.2 k))
        (‖e.1 - e.2 k‖ * (1 + 1 / (1 - r)) * 2))) := by
  set ρ := ‖e.1 - e.2 k‖ with hρ
  have hρ0 : 0 < ρ := norm_pos_iff.2 (sub_ne_zero.2 hE.2.2)
  rw [← hit_scale hρ0, ← halfPath_map (e.1, e.2 k), Measure.map_apply
    (show Measurable (fun h => halfPath (h, (e.1, e.2 k))) from
      measurable_halfPath.comp (measurable_id.prodMk measurable_const))
    (measurable_hits (realBall_closed _ _))]
  refine measure_mono ?_
  rintro h ⟨q, hq, hlt⟩
  refine not_disjoint_iff.2 ⟨(halfPath (h, (e.1, e.2 k))).run q, ?_, ?_⟩
  · show (halfPath (h, (e.1, e.2 k))).run q ∈ _
    rw [N17_2Window.run_eq]
    exact ⟨_, (projIcc 0 1 zero_le_one (q : ℝ)).2, by rw [N17_2Window.run_eq]; simp⟩
  · refine ⟨value ((halfPath (h, (e.1, e.2 k))).run q),
      mem_closedBall_iff_norm.2 hlt.le, ?_⟩
    change (halfPath (h, (e.1, e.2 k))).run q ≠ pole at hq
    show pt (value _) = _
    induction hh : (halfPath (h, (e.1, e.2 k))).run q using OnePoint.rec with
    | infty => exact absurd hh hq
    | coe z => rfl

theorem exists_near {e : CallerEndpoints} (h : DenseList e) {δ θ : ℝ} (hδ : 0 < δ) (hθ : 0 < θ) :
    ∃ k, 1 - θ < S04.turn e.1 (e.2 k) ∧ ‖e.1 - e.2 k‖ < δ := by
  have hx : ‖e.1‖ = 1 := h.1.1
  have hx0 : e.1 ≠ 0 := norm_ne_zero_iff.1 (by rw [hx]; exact one_ne_zero)
  have hc : ContinuousAt Complex.arg 1 := Complex.continuousAt_arg (by simp)
  obtain ⟨c, hc0, hcs⟩ := Metric.continuousAt_iff.1 hc (2 * Real.pi * θ) (by positivity)
  rw [Complex.arg_one] at hcs
  let O : Set ℂ := {z | (z / e.1).im < 0} ∩ Metric.ball e.1 (min c δ)
  have hO : IsOpen O := (isOpen_lt (Complex.continuous_im.comp (continuous_id.div_const _))
    continuous_const).inter Metric.isOpen_ball
  have hne : (O ∩ S04.boundaryCircle).Nonempty := by
    have hcont : Continuous fun t : ℝ => e.1 * Complex.exp ((t : ℂ) * Complex.I) := by fun_prop
    have h0 : e.1 * Complex.exp (((0 : ℝ) : ℂ) * Complex.I) = e.1 := by simp
    have h1 : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), e.1 * Complex.exp ((t : ℂ) * Complex.I) ∈
        Metric.ball e.1 (min c δ) := hcont.continuousAt.eventually_mem (by
      rw [h0]; exact Metric.ball_mem_nhds _ (lt_min hc0 hδ))
    obtain ⟨a, ha, has⟩ := Metric.eventually_nhds_iff.1 h1
    let t := -min (a / 2) 1
    have ht0 : 0 < min (a / 2) 1 := lt_min (by linarith) one_pos
    refine ⟨e.1 * Complex.exp ((t : ℂ) * Complex.I), ⟨?_, has ?_⟩, ?_⟩
    · show (e.1 * Complex.exp ((t : ℂ) * Complex.I) / e.1).im < 0
      rw [mul_div_cancel_left₀ _ hx0, Complex.exp_ofReal_mul_I_im, show t = -min (a / 2) 1 from rfl,
        Real.sin_neg, neg_lt_zero]
      exact Real.sin_pos_of_pos_of_lt_pi ht0
        ((min_le_right _ _).trans_lt (by linarith [Real.pi_gt_three]))
    · rw [Real.dist_0_eq_abs, show t = -min (a / 2) 1 from rfl, abs_neg, abs_of_pos ht0]
      exact (min_le_left _ _).trans_lt (by linarith)
    · show ‖_‖ = 1
      rw [norm_mul, hx, Complex.norm_exp_ofReal_mul_I, one_mul]
  obtain ⟨k, hk, hkb⟩ := h.2 O hO hne
  have hd := Metric.mem_ball.1 hkb
  refine ⟨k, ?_, ?_⟩
  · have h2 : dist (e.2 k / e.1) 1 < c := by
      rw [dist_eq_norm, show e.2 k / e.1 - 1 = (e.2 k - e.1) / e.1 by field_simp, norm_div, hx,
        div_one, ← dist_eq_norm]
      exact hd.trans_le (min_le_left _ _)
    have h3 := hcs h2
    rw [Real.dist_0_eq_abs] at h3
    have h4 : (e.2 k / e.1).arg < 0 := Complex.arg_neg_iff.2 hk
    unfold S04.turn
    rw [ite_eq_right (not_le.2 h4)]
    have h5 := (abs_lt.1 h3).1
    have hp : 0 < 2 * Real.pi := by positivity
    have h6 : -θ < (e.2 k / e.1).arg / (2 * Real.pi) := by
      rw [lt_div_iff₀ hp]; linarith
    linarith
  · rw [← dist_eq_norm, dist_comm]
    exact hd.trans_le (min_le_right _ _)

/-- **For every dense list some path to a target near the source misses a compact set.** -/
theorem fresh_nearMiss : FreshFact NearMiss := by
  intro μ hμ hd
  let N := toMeasurable (chordal 4 lineWord) {c | ¬ (c.Simple ∧ halfChord c)}
  have hN0 : chordal 4 lineWord N = 0 := (measure_toMeasurable _).trans (ae_iff.1 ae_simple_chord)
  have h1 : ∀ k, ∀ᵐ w ∂μ.prod (gffLaw dWin (fun _ => 0)),
      (halfPath (w.2, (w.1.1, w.1.2 k))).Simple ∧ halfChord (halfPath (w.2, (w.1.1, w.1.2 k))) := by
    intro k
    have := ae_random μ (e := fun e => (e.1, e.2 k))
      (measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd)) (S := Prod.snd ⁻¹' N)
      (measurable_snd (measurableSet_toMeasurable _ _))
      fun ω => measure_eq_zero_iff_ae_notMem.1 hN0
    filter_upwards [this] with w hw
    by_contra hn
    exact hw (subset_toMeasurable _ _ hn)
  have h2 : ∀ m : ℕ, ∀ᵐ w ∂μ.prod (gffLaw dWin (fun _ => 0)),
      ∃ k, 1 - 1 / ((m : ℝ) + 2) < S04.turn w.1.1 (w.1.2 k) ∧
        w ∉ nearHit (1 - 1 / ((m : ℝ) + 2)) k := by
    intro m
    set r := 1 - 1 / ((m : ℝ) + 2) with hr
    let B : Set (CallerEndpoints × Fld dWin) :=
      ⋂ k, {w | r < S04.turn w.1.1 (w.1.2 k)}ᶜ ∪ nearHit r k
    have hB : MeasurableSet B := MeasurableSet.iInter fun k =>
      (measurableSet_lt measurable_const (P91.measurable_turn.comp
        (measurable_fst.fst.prodMk ((measurable_pi_apply k).comp measurable_fst.snd)))).compl.union
        (measurable_nearHit r k)
    have h0 : (μ.prod (gffLaw dWin (fun _ => 0))) B = 0 := by
      rw [Measure.measure_prod_null hB]
      filter_upwards [hd] with e he
      refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
      rw [Pi.zero_apply, zero_add]
      have hε' : (0 : ℝ≥0∞) < ε := ENNReal.coe_pos.2 hε
      obtain ⟨η1, h1, p1⟩ := hit_small (a := 1) one_ne_zero hε'
      obtain ⟨η2, h2, p2⟩ := hit_small (a := -1) (by norm_num) hε'
      have hr1 : 0 < 1 + 1 / (1 - r) := by
        rw [hr]; have : 0 < 1 / ((m : ℝ) + 2) := by positivity
        have : 0 < 1 - (1 - 1 / ((m : ℝ) + 2)) := by linarith
        positivity
      obtain ⟨k, hk1, hk2⟩ := exists_near he
        (δ := min η1 η2 / ((1 + 1 / (1 - r)) * 2)) (θ := 1 / ((m : ℝ) + 2))
        (by have := lt_min h1 h2; positivity) (by positivity)
      have hk3 : ‖e.1 - e.2 k‖ * (1 + 1 / (1 - r)) * 2 ≤ min η1 η2 := by
        rw [lt_div_iff₀ (by positivity)] at hk2; linarith
      calc gffLaw dWin (fun _ => 0) (Prod.mk e ⁻¹' B)
          ≤ gffLaw dWin (fun _ => 0) (Prod.mk e ⁻¹' nearHit r k) := measure_mono fun h hh =>
            (mem_iInter.1 hh k).resolve_left fun hn => hn hk1
        _ ≤ _ := prob_nearHit (he.1.ends k)
        _ ≤ ε := by
          rcases nearSign_cases e.1 (e.2 k) with hs | hs <;> rw [hs]
          · exact (measure_mono (hits_mono (image_mono (Metric.closedBall_subset_closedBall
              (hk3.trans (min_le_left _ _)))))).trans p1.le
          · exact (measure_mono (hits_mono (image_mono (Metric.closedBall_subset_closedBall
              (hk3.trans (min_le_right _ _)))))).trans p2.le
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with w hw
    by_contra hn
    push Not at hn
    refine hw (mem_iInter.2 fun k => ?_)
    by_cases hk : r < S04.turn w.1.1 (w.1.2 k)
    · exact Or.inr (hn k hk)
    · exact Or.inl hk
  have hg : ∀ᵐ w ∂μ.prod (gffLaw dWin (fun _ => 0)), DenseList w.1 :=
    Measure.quasiMeasurePreserving_fst.ae hd
  filter_upwards [ae_all_iff.2 h1, ae_all_iff.2 h2, hg] with w a1 a2 a3 m
  obtain ⟨k, hk, hkn⟩ := a2 m
  refine ⟨k, hk, ?_⟩
  by_contra hh
  exact hkn (nearHit_of_meets (a3.1.ends k) (a1 k).2 (a1 k).1
    (by have : 0 < 1 / ((m : ℝ) + 2) := by positivity
        linarith) hh)

end CriticalFK.P227
#print axioms CriticalFK.P227.fresh_nearMiss
