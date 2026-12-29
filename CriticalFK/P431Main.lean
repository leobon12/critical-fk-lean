import CriticalFK.P431Cut

/-! P431, part 5: the joint space. A stage of `Y`, and `X` drawn from the conditional law of the trunk given its first piece. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P431
attribute [-instance] IGBlueprint.curveTopology
open IGBlueprint.Lib.N10_6Fin IGBlueprint.Lib.StrongMarkov

theorem toMinusOne_eq : S41.toMinusOne = mv := by
  funext p
  show exchange (translate 1 (exchange p)) = _
  induction p using OnePoint.rec with
  | infty =>
    show exchange (translate 1 (exchange pole)) = mv pole
    rw [N33_1Fin.exchange_pole, mv_pole]
    show exchange (pt (0 + 1)) = _
    rw [N33_1Fin.exchange_pt (by norm_num)]
    show pt _ = pt _
    congr 1; push_cast; norm_num
  | coe z =>
    show exchange (translate 1 (exchange (pt z))) = mv (pt z)
    by_cases h0 : z = 0
    · subst h0
      rw [N33_1Fin.exchange_zero, mv_zero]
      show exchange pole = _
      exact N33_1Fin.exchange_pole
    · rw [N33_1Fin.exchange_pt h0]
      show exchange (pt (-z⁻¹ + 1)) = _
      by_cases h1 : z = 1
      · subst h1
        rw [show (-(1 : ℂ)⁻¹ + 1) = 0 by norm_num, N33_1Fin.exchange_zero, ← mv_one]
        simp [realPt]
      · have h2 : (1 : ℂ) - z ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
        have h3 : -z⁻¹ + 1 = -(1 - z) / z := by field_simp; ring
        rw [h3, N33_1Fin.exchange_pt (div_ne_zero (neg_ne_zero.2 h2) h0), mv_pt h1]
        congr 1; field_simp

theorem view_cont {v : ℝ} (hv : 0 < v) : Continuous (S41.viewSphere v) := by
  have h1 : Continuous (atInfinity fun z => (v : ℂ) * z) := N61_1.continuous_dilation hv.ne'
  have h2 : Continuous (IGBlueprint.translate (-(v : ℂ))) := by
    refine OnePoint.continuous_map (continuous_id.add continuous_const) ?_
    rw [Filter.coclosedCompact_eq_cocompact]
    exact (Homeomorph.addRight (-(v : ℂ))).isClosedEmbedding.tendsto_cocompact
  exact h2.comp (h1.comp N17_2Rev.continuous_exchange)

theorem view_closed {v : ℝ} (hv : 0 < v) : MapsTo (S41.viewSphere v) (closure half) (closure half) := by
  refine MapsTo.closure ?_ (view_cont hv)
  rintro _ ⟨z, hz, rfl⟩
  have h0 : 0 < z.im := hz
  have hz0 : z ≠ 0 := by rintro rfl; simp at h0
  rw [view_pt v hz0]
  refine ⟨_, ?_, rfl⟩
  show 0 < (-(v : ℂ) - v / z).im
  rw [Complex.sub_im, Complex.neg_im, Complex.ofReal_im, Complex.div_im, Complex.ofReal_im, Complex.ofReal_re]
  have := Complex.normSq_pos.2 hz0
  have h1 : 0 < v * z.im / Complex.normSq z := by positivity
  simp only [zero_mul, zero_div, neg_zero, zero_sub]
  linarith

theorem dil_closed {x : ℝ} (hx : 0 < x) : MapsTo (dilation x) (closure half) (closure half) := by
  refine MapsTo.closure ?_ (N61_1.continuous_dilation hx.ne')
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨_, ?_, rfl⟩
  show 0 < ((x : ℂ) * z).im
  rw [Complex.re_ofReal_mul x z |> fun _ => Complex.im_ofReal_mul x z]
  exact mul_pos hx hz

/-! ## The points of the space -/

/-- What holds for almost every trunk `X`. -/
structure Good1 (X : Curve) : Prop where
  good : N4_5I.Good X
  chord : N5_3Fin.Good X
  null : volume X.realTrace = 0
  off : realPt (-1) ∉ X.trace
  far : ∀ R : ℝ, ∃ x ∈ Side.left.ray, R < |x| ∧ realPt x ∈ X.trace

theorem ae_good1 : ∀ᵐ X ∂chordal 4 trunk, Good1 X := by
  filter_upwards [ae_good trunk_legal, N14_2.ordinary_null ord4 trunk_legal, N14_2.ordinary_polar ord4 trunk_legal (x := -1) (by norm_num),
    ae_far .left] with X h1 h2 h3 h4
  exact ⟨h1.1, h1.2, h2, h3, h4⟩

/-- **The geometry of one point of the space.** -/
theorem point {a : Stage} {X : Curve} (ha : Fine1 a) (hX : Good1 X) (he : X.through behindL = (piece1 a).map mv) :
    ∃ (x : ℝ) (p : Piece) (v t t' : ℝ), 0 < x ∧ a.reword trunk (Tm St1 a) = two (-x) 0 ∧
      IsPiece half (walls (sideOf .left) fun _ => X) p ∧ 0 < v ∧ p.F (realPt (-v)) = realPt (-1) ∧ t ∈ Ioo (0 : ℝ) 1 ∧ t' ∈ Ioo (0 : ℝ) 1 ∧
      X.run t = p.F pole ∧ X.part 0 t = (a.path.map mv).part 0 t' ∧
      (a.path.map mv).part t' 1 = ((rest1 a).map (dilation x⁻¹)).map (p.F ∘ S41.viewSphere v) := by
  obtain ⟨q, hq, hs, hb, hl, hf⟩ := first_pocket hX.good hX.chord hX.off hX.far
  obtain ⟨e1, e2, hT0, hTl⟩ := piece_eq ha
  have hb' := hb
  obtain ⟨_, ⟨w, hw, rfl⟩, hw'⟩ := hb'
  rw [hs, left_ray] at hw
  have hqv : q.chart (realPt (- -w)) = realPt (-1) := by rw [neg_neg]; exact hw'
  have hcut : (a.segment (Tm St1 a)).map mv = X.part 0 q.last := by rw [e2, ← he, ← hf]; rfl
  obtain ⟨x, hx, hword, hform⟩ := chart_main ha.reg hT0 hTl.le hX.chord hX.null hq hs hb (neg_pos.2 hw) hqv hcut
  obtain ⟨p, hp, -, hpF, -⟩ := S15A4.pocket_piece_chart hX.chord hq hs
  have hI : a.path.firstTime behindR ∈ unitInterval := ⟨ha.time.1.le, ha.time.2.le⟩
  have hY := ha.good
  have hYc : a.path.trace ⊆ closure half := hY.2.2.2
  obtain ⟨θ, hθ, hp1, hp2⟩ := N10_7Fin.map_parts hY.1 hYc mv_cont.continuousOn mv_inj.injOn hI
  have hrun : (a.path.map mv).run θ = mv (a.path.run (a.path.firstTime behindR)) := by
    rw [← N1_1J.part_finish _ 0 θ, hp1, N6_3Fin.map_finish_of mv_cont, N1_1J.part_finish]
  have hm := N7_4Fin.map_facts' (c := a.path) mv_cont.continuousOn
  refine ⟨x, p, -w, q.last, θ, hx, hword, hp, neg_pos.2 hw, by rw [hpF]; exact hqv, ⟨hq.1.trans_lt hq.2.1, hl⟩, ⟨hθ.1.lt_of_ne fun h => ?_,
    hθ.2.lt_of_ne fun h => ?_⟩, by rw [hpF]; exact hq.2.2.2.2.1.1.2.2.symm, ?_, ?_⟩
  · rw [← h, hm.1] at hrun
    exact ha.time.1.ne (hY.1 ⟨le_rfl, zero_le_one⟩ hI (mv_inj hrun))
  · rw [h, hm.2.1] at hrun
    exact ha.time.2.ne (hY.1 hI ⟨zero_le_one, le_rfl⟩ (mv_inj hrun).symm)
  · rw [hp1, ← hcut, e2, e1]; rfl
  · have hg := Gd.gst ha.mem.1
    obtain ⟨h1, h2⟩ := N11_4Gate.tail_cut ha.facts hg hT0 hTl
    have er : rest1 a = StageMarkov.rpath trunk (Tm St1 a) a := by
      show rpathAt trunk (Tm St1) a = _
      rw [rpathAt_congr trunk (T := Tm St1) (T' := fun _ => Tm St1 a) rfl, rpathAt_eq_rpath trunk _ (Gd.cont ha.mem.1)]
    rw [← er] at h1 h2
    have h3 : a.path.part (a.path.firstTime behindR) 1 = (rest1 a).map (a.zipChart (Tm St1 a)) := by
      rw [← N10_7Fin.after_part hY.1 hI, ← h1, e2, e1]; rfl
    have hzc : ContinuousOn (a.zipChart (Tm St1 a)) (closure half) := (ha.reg.geo hT0 hTl.le).cont
    have hdc := N61_1.continuous_dilation (inv_ne_zero hx.ne')
    have hsub : S41.viewSphere (-w) '' (dilation x⁻¹ '' (rest1 a).trace) ⊆ closure half := by
      rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact view_closed (neg_pos.2 hw) (dil_closed (inv_pos.2 hx) (h2 hz))
    rw [hp2, h3, N67_1Fin.map_map' (hzc.mono h2) mv_cont.continuousOn, N67_1Fin.map_map' hdc.continuousOn, hpF]
    · exact map_congr_half (fun z hz => hform z hz) h2
    · rw [hpF]
      exact hq.2.2.2.2.1.1.1.2.comp (view_cont (neg_pos.2 hw)).continuousOn fun z hz => hsub (mem_image_of_mem _ hz)

/-! ## The space -/

instance : Nonempty Curve := ⟨Curve.const pole⟩

/-- The image of the first piece. -/
abbrev head1 (a : Stage) : Curve := (piece1 a).map mv
theorem meas_head : Measurable head1 := meas_mv.comp meas_piece

theorem head_law : μ1.map head1 = (chordal 4 trunk).map fun c => c.through behindL := by
  rw [first_law]
  show _ = (μ1.map Stage.path).map _
  have h1 : Measurable fun c : Curve => (c.through behindR).map mv := meas_mv.comp (meas_first closed_R)
  rw [AEMeasurable.map_map_of_aemeasurable h1.aemeasurable path_aem]
  refine Measure.map_congr ?_
  filter_upwards [ae_fine] with a ha
  exact congrArg (fun c : Curve => c.map mv) (piece_eq ha).1

instance prob_lam : IsProbabilityMeasure (chordal 4 trunk) := StageLaw.isProbabilityMeasure_chordal ord4.1 trunk_legal.1

/-- The conditional law of the trunk given its first piece, read at the image of the first piece of `Y`. -/
def cond1 : Kernel Curve Curve := condDistrib id (fun c : Curve => c.through behindL) (chordal 4 trunk)
def ker1 : Kernel Stage Curve := cond1.comap head1 meas_head
/-- The measure of the space. -/
def P1 : Measure (Stage × Curve) := μ1 ⊗ₘ ker1

instance : IsMarkovKernel cond1 := by unfold cond1; infer_instance
instance : IsMarkovKernel ker1 := by unfold ker1; infer_instance
instance : IsProbabilityMeasure P1 := by unfold P1; have := prob_μ1; infer_instance

theorem map_fst : P1.map Prod.fst = μ1 := by have := prob_μ1; exact Measure.fst_compProd μ1 ker1

theorem meas_hpair : Measurable fun e : Stage × Curve => (head1 e.1, e.2) := (meas_head.comp measurable_fst).prodMk measurable_snd
theorem meas_thr : Measurable fun c : Curve => (c.through behindL, c) := (meas_first closed_L).prodMk measurable_id'

theorem map_pair : P1.map (fun e => (head1 e.1, e.2)) = (chordal 4 trunk).map fun c => (c.through behindL, c) := by
  have := prob_μ1
  have := prob_lam
  have h1 := N28_2Fin.compProd_comap_map meas_head head_law cond1 (F := id) measurable_id meas_head (ae_of_all _ fun _ => rfl)
  rw [Kernel.comap_id] at h1
  exact h1.trans (compProd_map_condDistrib (μ := chordal 4 trunk) (X := fun c : Curve => c.through behindL) (Y := id)
    (meas_first closed_L).aemeasurable measurable_id.aemeasurable)

theorem map_snd : P1.map Prod.snd = chordal 4 trunk := by
  have h1 := congrArg (Measure.map Prod.snd) map_pair
  rw [Measure.map_map measurable_snd meas_hpair, Measure.map_map measurable_snd meas_thr] at h1
  exact h1.trans Measure.map_id

theorem ae_rel : ∀ᵐ e ∂P1, e.2.through behindL = head1 e.1 := by
  have h1 : ∀ᵐ y ∂P1.map (fun e => (head1 e.1, e.2)), y.2.through behindL = y.1 := by
    rw [map_pair]
    exact (ae_map_iff meas_thr.aemeasurable (measurableSet_eq_fun ((meas_first closed_L).comp measurable_snd) measurable_fst)).2
      (ae_of_all _ fun _ => rfl)
  exact ae_of_ae_map meas_hpair.aemeasurable h1

theorem ae_left {p : Stage → Prop} (h : ∀ᵐ a ∂μ1, p a) : ∀ᵐ e ∂P1, p e.1 :=
  ae_of_ae_map measurable_fst.aemeasurable (by rw [map_fst]; exact h)

theorem ae_right {p : Curve → Prop} (h : ∀ᵐ X ∂chordal 4 trunk, p X) : ∀ᵐ e ∂P1, p e.2 :=
  ae_of_ae_map measurable_snd.aemeasurable (by rw [map_snd]; exact h)

/-- **The word after the first visit** is that of `viewLaw`, dilated by the scale read from the first piece. -/
theorem ae_word {ξ : Curve → ℝ} (hmark : ∀ᵐ a ∂μ1, markL a (Tm St1 a) = ξ (piece1 a)) :
    ∀ᵐ a ∂μ1, a.reword trunk (Tm St1 a) = two (-(scale ξ (piece1 a) : ℝ)) 0 := by
  have := prob_μ1
  have h1 : ∀ᵐ e ∂P1, ∃ x : ℝ, 0 < x ∧ e.1.reword trunk (Tm St1 e.1) = two (-x) 0 := by
    filter_upwards [ae_left ae_fine, ae_right ae_good1, ae_rel] with e h1 h2 h3
    obtain ⟨x, -, -, -, -, h4, h5, -⟩ := point h1 h2 h3
    exact ⟨x, h4, h5⟩
  filter_upwards [Measure.ae_ae_of_ae_compProd h1, hmark] with a h2 h3
  obtain ⟨-, x, hx, h4⟩ := h2.exists
  have h5 : markL a (Tm St1 a) = -x := congrArg (fun w : Word => (w.left.getD 0 (0, 0)).1) h4
  rw [h4, scale_eq hx (h3.symm.trans h5)]

/-- The rest of `Y` in the normalized chart. -/
def line1 (ξ : Curve → ℝ) (a : Stage) : Curve := norm1 ξ (piece1 a) (rest1 a)

theorem meas_line {ξ : Curve → ℝ} (hξ : Measurable ξ) : Measurable (line1 ξ) := meas_norm2 hξ meas_piece meas_rest

theorem sect (ξ : Curve → ℝ) (A B : Set Curve) (a : Stage) : ker1 a (Prod.mk a ⁻¹' ((fun e : Stage × Curve => (e.2, line1 ξ e.1)) ⁻¹' A ×ˢ B)) =
    cond1 ((piece1 a).map mv) A * B.indicator 1 (line1 ξ a) := by
  show cond1 (head1 a) _ = _
  by_cases h : line1 ξ a ∈ B
  · rw [indicator_of_mem h, Pi.one_apply, mul_one]
    refine congrArg _ ?_
    ext c; exact ⟨fun h => h.1, fun h' => ⟨h', h⟩⟩
  · rw [indicator_of_notMem h, mul_zero]
    have e : Prod.mk a ⁻¹' ((fun e : Stage × Curve => (e.2, line1 ξ e.1)) ⁻¹' A ×ˢ B) = ∅ := by
      ext c; exact ⟨fun h' => h h'.2, fun h => h.elim⟩
    rw [e, measure_empty]

/-- **`X` and the line are independent.** -/
theorem joint_law {ξ : Curve → ℝ} (hξ : Measurable ξ) (hmark : ∀ᵐ a ∂μ1, markL a (Tm St1 a) = ξ (piece1 a)) :
    P1.map (fun e => (e.2, line1 ξ e.1)) = (chordal 4 trunk).prod S41.viewLaw := by
  have := prob_μ1
  have := prob_lam
  have := prob_view
  have hind := indep hξ (ae_word hmark)
  have mZ : Measurable fun e : Stage × Curve => (e.2, line1 ξ e.1) := measurable_snd.prodMk ((meas_line hξ).comp measurable_fst)
  symm
  refine Measure.prod_eq fun A B hA hB => ?_
  have mκ : Measurable fun u : Curve => cond1 (u.map mv) A := (Kernel.measurable_coe cond1 hA).comp meas_mv
  have mB : Measurable (B.indicator (1 : Curve → ℝ≥0∞)) := measurable_one.indicator hB
  have e1 : P1.map (fun e => (e.2, line1 ξ e.1)) (A ×ˢ B) = ∫⁻ a, cond1 ((piece1 a).map mv) A * B.indicator 1 (line1 ξ a) ∂μ1 := by
    rw [Measure.map_apply mZ (hA.prod hB), P1, Measure.compProd_apply (mZ (hA.prod hB))]
    exact lintegral_congr fun a => sect ξ A B a
  have e2 : ∫⁻ a, cond1 ((piece1 a).map mv) A * B.indicator 1 (line1 ξ a) ∂μ1 =
      ∫⁻ y, cond1 (y.1.map mv) A * B.indicator 1 y.2 ∂(μ1.map piece1).prod S41.viewLaw := by
    have hind' : μ1.map (fun a => (piece1 a, line1 ξ a)) = (μ1.map piece1).prod S41.viewLaw := hind
    rw [← hind']
    exact (lintegral_map (μ := μ1) (f := fun y : Curve × Curve => cond1 (y.1.map mv) A * B.indicator 1 y.2) (g := fun a => (piece1 a, line1 ξ a))
      ((mκ.comp measurable_fst).mul (mB.comp measurable_snd)) (meas_piece.prodMk (meas_line hξ))).symm
  have e3 : chordal 4 trunk A = ∫⁻ a, cond1 ((piece1 a).map mv) A ∂μ1 := by
    rw [← map_snd, Measure.map_apply measurable_snd hA, P1, Measure.compProd_apply (measurable_snd hA)]
    rfl
  rw [e1, e2, lintegral_prod_mul mκ.aemeasurable mB.aemeasurable, lintegral_indicator_one hB, lintegral_map mκ meas_piece, e3]

theorem path_aem' : AEMeasurable (fun e : Stage × Curve => e.1.path) P1 :=
  (show AEMeasurable Stage.path (P1.map Prod.fst) by rw [map_fst]; exact path_aem).comp_measurable measurable_fst

theorem path_law : P1.map (fun e : Stage × Curve => e.1.path) = chordal 4 trunk := by
  have h2 : AEMeasurable Stage.path (P1.map Prod.fst) := by rw [map_fst]; exact path_aem
  have h3 := AEMeasurable.map_map_of_aemeasurable h2 measurable_fst.aemeasurable
  rw [map_fst] at h3
  exact h3.symm

/-- **`S41.Q7_target`**, without hypotheses. -/
theorem Q7_target_of : CriticalFK.S41.Q7_target := by
  obtain ⟨ξ, hξ, hmark⟩ := exists_mark
  have mZ : Measurable fun e : Stage × Curve => (e.2, line1 ξ e.1) := measurable_snd.prodMk ((meas_line hξ).comp measurable_fst)
  refine ⟨Stage × Curve, inferInstance, P1, fun e => e.2, fun e => e.1.path.map mv, fun e => line1 ξ e.1, inferInstance, ⟨mZ.aemeasurable, ?_⟩,
    ⟨meas_mv.comp_aemeasurable path_aem', ?_⟩, ?_⟩
  · rw [joint_law hξ hmark, trunk_law]
  · rw [trunk_law, toMinusOne_eq, ← path_law, AEMeasurable.map_map_of_aemeasurable meas_mv.aemeasurable path_aem']; rfl
  · filter_upwards [ae_left ae_fine, ae_right ae_good1, ae_rel, ae_left (ae_word hmark)] with e h1 h2 h3 h4
    obtain ⟨x, p, v, t, t', hx, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := point h1 h2 h3
    have hxs : x = scale ξ (piece1 e.1) :=
      neg_injective (congrArg (fun w : Word => (w.left.getD 0 (0, 0)).1) (h5.symm.trans h4))
    refine ⟨p, v, t, t', h6, h7, h8, h9, h10, h11, h12, h13.trans ?_⟩
    rw [hxs]; rfl

end CriticalFK.P431
