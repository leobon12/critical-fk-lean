import MoT.S24BRBK

/-! P433, part G: the free field about the tag as a function of a Brownian motion (the radial path inside the half-disk) and of an
INDEPENDENT rest; the lateral field of the rest is, near the tag, a field `Y'` independent of everything outside, plus a harmonic
function which vanishes at 0. For all parameters at once. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.For MoT.S03F1 MoT.Sk24t MoT.S24N9A MoT.S24BRB
open MoT.S24N15A (farW mem_far far_le)
open scoped ENNReal NNReal unitInterval
namespace CriticalFK.P433

abbrev Om : Type := HField × I
abbrev P1 : Measure Om := freeH.prod (volume : Measure I)
abbrev latL : Measure HField := gaussField hWin latH

/-- The radial path from its two halves. -/
def gl (w : MoT.HalfPath) (p : C(ℝ, ℝ)) : C(ℝ, ℝ) := ⟨fun x => p x + √2 * w (-x).toNNReal, by fun_prop⟩

theorem gl_hp {X : C(ℝ, ℝ)} (h0 : X 0 = 0) : gl (hp X) (ps X) = X := by
  ext x
  show X (max x 0) + √2 * ((√2)⁻¹ * X (-(((-x).toNNReal : ℝ≥0) : ℝ))) = X x
  rw [mul_inv_cancel_left₀ (Real.sqrt_ne_zero'.2 two_pos)]
  rcases le_total 0 x with h | h
  · rw [max_eq_left h, Real.toNNReal_of_nonpos (by linarith)]; simp [h0]
  · rw [max_eq_right h, h0, Real.coe_toNNReal _ (by linarith), neg_neg, zero_add]

/-- The field from the two halves and the lateral field. -/
def mk (r : MoT.HalfPath × C(ℝ, ℝ) × HField) : HField := r.2.2 + regular hWin fun z => gl r.1 r.2.1 (Real.log ‖z‖)

theorem measurable_gl : Measurable fun r : MoT.HalfPath × C(ℝ, ℝ) × HField => gl r.1 r.2.1 :=
  ContinuousMap.measurable_iff_eval.2 fun x => ((ContinuousMap.measurable_eval x).comp (measurable_fst.comp measurable_snd)).add
    (((ContinuousMap.measurable_eval (-x).toNNReal).comp measurable_fst).const_mul _)

theorem measurable_mk : Measurable mk :=
  S03S2.meas_add (measurable_snd.comp measurable_snd) (S03S2.meas_reg_cont (fun _ => S03S2.meas_path measurable_gl _) fun r => cont_path (gl r.1 r.2.1))

theorem rad_prob : IsProbabilityMeasure (S03F3.radLaw 2) := (S03F3.radLaw_spec zero_le_two).1

/-- The law of the outer path and the lateral field. -/
def restLaw : Measure (C(ℝ, ℝ) × HField) := ((S03F3.radLaw 2).prod latL).map fun q => (ps q.1, q.2)

theorem meas_rest : Measurable fun q : C(ℝ, ℝ) × HField => (ps q.1, q.2) := (measurable_ps.comp measurable_fst).prodMk measurable_snd

theorem split_law : ((S03F3.radLaw 2).prod latL).map (fun q => (hp q.1, (ps q.1, q.2))) = MoT.wiener.prod restLaw := by
  have := rad_prob
  have p1 : MeasurePreserving (fun q : C(ℝ, ℝ) × HField => hp q.1) ((S03F3.radLaw 2).prod latL) MoT.wiener :=
    (MeasurePreserving.mk measurable_hp hp_law).comp measurePreserving_fst
  have h := (indepFun_iff_map_prod_eq_prod_map_map p1.measurable.aemeasurable meas_rest.aemeasurable).1 hp_ind
  rw [h, p1.map_eq]; rfl

theorem rad_lat (R : HField → C(ℝ, ℝ)) (g : HField) : lat R g + regular hWin (fun z => R g (Real.log ‖z‖)) = g := by
  unfold lat; rw [reg_neg _ (cont_path _), neg_add_cancel_right]

theorem mv_bk (γ : ℝ) (G : HField) : mv γ (bk γ G) = G := by
  unfold bk mv
  rw [chg_comp γ (conf1 _) (conf1 _), show affChart 1 (-Real.exp 1) ∘ affChart 1 (Real.exp 1) = id by
    funext z; simp [affChart]]
  exact chg_id γ G

theorem mv_any (γ η : ℝ) : mv γ = mv η := funext fun G => (mv_comp G).trans (mv_comp G).symm

theorem bk_any (γ η : ℝ) : bk γ = bk η := funext fun G => by
  have h : mv γ (bk γ G) = mv γ (bk η G) := by rw [mv_bk, mv_any γ η, mv_bk]
  have := congrArg (bk γ) h
  rwa [bk_mv, bk_mv] at this

theorem measurable_bk (γ : ℝ) : Measurable (bk γ) := measurable_chg γ (conf1 _)

theorem add_four (Y : HField) {f g : ℂ → ℝ} (A u : ℝ) (cf : ContinuousOn f (points hWin)) (cg : ContinuousOn g (points hWin)) :
    shift (shift (Y + regular hWin f) A + regular hWin g) u = Y + regular hWin fun z => f z + (A + (g z + u)) := by
  have ca : ContinuousOn (fun _ : ℂ => A) (points hWin) := continuousOn_const
  have cu : ContinuousOn (fun _ : ℂ => u) (points hWin) := continuousOn_const
  have c2 : ContinuousOn (fun z => g z + u) (points hWin) := cg.add cu
  have c3 : ContinuousOn (fun z => A + (g z + u)) (points hWin) := ca.add c2
  rw [S03S2.reg_add (f := f) (g := fun z => A + (g z + u)) (S03S2.loc_cont cf) (S03S2.loc_cont c3),
    S03S2.reg_add (f := fun _ => A) (g := fun z => g z + u) (S03S2.loc_cont ca) (S03S2.loc_cont c2),
    S03S2.reg_add (f := g) (g := fun _ => u) (S03S2.loc_cont cg) (S03S2.loc_cont cu)]
  unfold shift
  simp only [add_assoc]

/-- **The coupling.** -/
theorem couple : ∃ (Y Y' Gs : Om → HField) (O : Om → Fld outW) (f : Fld outW → Fld farW) (D : Fld outW → ℝ) (G : MoT.HalfPath × Om → HField),
    Measurable Y ∧ Measurable Y' ∧ Measurable Gs ∧ Measurable O ∧ Measurable f ∧ Measurable D ∧ Measurable G ∧
    (MoT.wiener.prod P1).map G = freeH ∧ P1.map Gs = freeH ∧ P1.map Y = latL ∧ P1.map Y' = latL ∧ IndepFun Y' O P1 ∧
    (∀ q, restrictField farW (Gs q) = f (O q)) ∧
    (∀ᵐ p ∂MoT.wiener.prod P1, restrictField farW (G p) = restrictField farW (Gs p.2)) ∧
    (∀ᵐ p ∂MoT.wiener.prod P1, ∀ η a u : ℝ, nearFld η (tagFld η a 1 (G p) u) = restrictField halfUnit (Y p.2) +
      regular halfUnit fun z => √2 * p.1 (-Real.log ‖z‖).toNNReal + D (O p.2) + u + tagMean η a 1 (affChart 1 (Real.exp 1) z)) ∧
    (∀ᵐ q ∂P1, ∃ g, Ev g ∧ g 0 = 0 ∧ restrictField halfUnit (Y q) = restrictField halfUnit (Y' q) + regular halfUnit g) ∧
    ∀ s : ℝ, ∫⁻ q, ENNReal.ofReal (Real.exp (s * D (O q))) ∂P1 < ⊤ := by
  have h32 : Zip.Range (3 / 2) := ⟨by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num, by norm_num⟩
  obtain ⟨ρ, hm, hs, h0, hcv, hlaw, hexp⟩ := exists_mean (3 / 2)
  obtain ⟨R, mR, hR⟩ := S03F3.radial_half
  have HR : IsR R := ⟨mR, hR⟩
  obtain ⟨Fo, mFo, hFo⟩ := outer h32 hm hs h0 0
  obtain ⟨F, mF, hF, hFi, hFg⟩ := redrawn
  have p0 := rad_prob
  have mL : Measurable (lat R) := measurable_lat mR
  let D : Fld outW → ℝ := fun w => (Fo w).1
  have mD : Measurable D := measurable_fst.comp mFo
  -- the field from the pinned one
  let Ψ : HField → HField := fun V => shift (bk (3 / 2) V) (D (restrictField outW V))
  have mrO : Measurable (restrictField outW : HField → Fld outW) := measurable_rest out_le
  have mΨ : Measurable Ψ := by
    refine Lib.N2_3R.measurable_fld_iff.2 fun φ => ?_
    simp only [Ψ, shift_eval]
    exact ((LQGMetric.measurable_distOn_apply φ).comp (measurable_bk _)).add ((mD.comp mrO).mul_const _)
  have hΨ : freeH.map Ψ = freeH := by
    have mV : Measurable fun G : HField => pn ρ (mv (3 / 2) G) := (measurable_pn ρ).comp (measurable_mv _)
    have e : ∀ᵐ G ∂freeH, Ψ (pn ρ (mv (3 / 2) G)) = G := by
      filter_upwards [hFo] with G h
      have h1 : D (restrictField outW (pn ρ (mv (3 / 2) G))) = av ρ (mv (3 / 2) G) := by
        show (Fo _).1 = _
        rw [← h]; exact add_zero _
      show shift (bk _ _) _ = G
      rw [h1, ← bk_shift]
      have : shift (pn ρ (mv (3 / 2) G)) (av ρ (mv (3 / 2) G)) = mv (3 / 2) G := by
        show shift (shift _ _) _ = _
        rw [shift_shift, neg_add_cancel, S11T.shift_zero]
      rw [this, bk_mv]
    calc freeH.map Ψ = (freeH.map fun G => pn ρ (mv (3 / 2) G)).map Ψ := by rw [hlaw]
      _ = freeH.map fun G => Ψ (pn ρ (mv (3 / 2) G)) := Measure.map_map mΨ mV
      _ = freeH.map id := Measure.map_congr e
      _ = freeH := Measure.map_id
  have pf : MeasurePreserving (Prod.fst : Om → HField) P1 freeH := measurePreserving_fst
  have H1 : IsGauss hWin kerS P1 (Prod.fst : Om → HField) := (isGauss_iff_law measurable_fst.aemeasurable).2 (by rw [pf.map_eq]; exact gauss_freeH)
  have H2 : IsGauss hWin kerS P1 F := (isGauss_iff_law mF.aemeasurable).2 (by rw [hF]; exact gauss_freeH)
  have p2 : MeasurePreserving (fun q : C(ℝ, ℝ) × HField => q.2) ((S03F3.radLaw 2).prod latL) latL := measurePreserving_snd
  have hlat : ∀ {h : Om → HField}, Measurable h → IsGauss hWin kerS P1 h → P1.map (fun q => lat R (h q)) = latL := fun {h} mh H => by
    have h1 := lat_law HR H
    have m3 : Measurable fun ω => (R (h ω), lat R (h ω)) := (mR.comp mh).prodMk (mL.comp mh)
    rw [← p2.map_eq, ← h1.2, Measure.map_map p2.measurable m3]; rfl
  -- the new field about the tag
  let V : MoT.HalfPath × Om → HField := fun p => mk (p.1, (ps (R p.2.1), lat R p.2.1))
  have mrs : Measurable fun q : Om => (ps (R q.1), lat R q.1) := ((measurable_ps.comp mR).prodMk mL).comp measurable_fst
  have mV : Measurable V := measurable_mk.comp (measurable_fst.prodMk (mrs.comp measurable_snd))
  have hrs : P1.map (fun q : Om => (ps (R q.1), lat R q.1)) = restLaw := by
    have h1 := (lat_law HR H1).2
    unfold restLaw
    have m3 : Measurable fun ω : Om => (R ω.1, lat R ω.1) := (mR.comp measurable_fst).prodMk (mL.comp measurable_fst)
    rw [← h1, Measure.map_map meas_rest m3]; rfl
  have hV : (MoT.wiener.prod P1).map V = freeH := by
    have e1 : (MoT.wiener.prod P1).map (fun p : MoT.HalfPath × Om => (p.1, (ps (R p.2.1), lat R p.2.1))) = MoT.wiener.prod restLaw :=
      ((MeasurePreserving.id MoT.wiener).prod (MeasurePreserving.mk mrs hrs)).map_eq
    have m1 : Measurable fun p : MoT.HalfPath × Om => (p.1, (ps (R p.2.1), lat R p.2.1)) := measurable_fst.prodMk (mrs.comp measurable_snd)
    have m2 : Measurable fun q : C(ℝ, ℝ) × HField => (hp q.1, (ps q.1, q.2)) := (measurable_hp.comp measurable_fst).prodMk meas_rest
    have m3 : Measurable fun G : HField => (R G, lat R G) := mR.prodMk mL
    have h1 : freeH.map (fun G => (R G, lat R G)) = (S03F3.radLaw 2).prod latL := (lat_law HR gauss_id).2
    calc (MoT.wiener.prod P1).map V = ((MoT.wiener.prod P1).map fun p : MoT.HalfPath × Om => (p.1, (ps (R p.2.1), lat R p.2.1))).map mk :=
          (Measure.map_map measurable_mk m1).symm
      _ = freeH.map fun G => mk (hp (R G), (ps (R G), lat R G)) := by
          rw [e1, ← split_law, Measure.map_map measurable_mk m2, ← h1, Measure.map_map (measurable_mk.comp m2) m3]; rfl
      _ = freeH.map id := by
          refine Measure.map_congr ?_
          filter_upwards [HR.zero gauss_id] with G h
          show lat R G + regular hWin (fun z => gl (hp (R G)) (ps (R G)) (Real.log ‖z‖)) = G
          rw [gl_hp (X := R G) h]; exact rad_lat R G
      _ = freeH := Measure.map_id
  have hw0 : ∀ᵐ p ∂MoT.wiener.prod P1, (p.1 : MoT.HalfPath) 0 = 0 := Measure.quasiMeasurePreserving_fst.ae S09C.ae_zero_wiener
  have hR0 : ∀ᵐ p ∂MoT.wiener.prod P1, R p.2.1 0 = 0 := Measure.quasiMeasurePreserving_snd.ae (HR.zero H1)
  have hVo : ∀ᵐ p ∂MoT.wiener.prod P1, restrictField outW (V p) = restrictField outW p.2.1 := by
    filter_upwards [hw0] with p h
    rw [out_eq R p.2.1]
    show restrictField outW (lat R p.2.1 + regular hWin fun z => gl p.1 (ps (R p.2.1)) (Real.log ‖z‖)) = _
    rw [S03S2.rest_add out_le, S03S2.rest_add out_le, S03S2.rest_reg out_le (S03S2.loc_cont (cont_path _)),
      S03S2.rest_reg out_le (S03S2.loc_cont (cont_path _))]
    refine congrArg _ (S03S2.reg_congr fun z hz => ?_)
    show ps (R p.2.1) (Real.log ‖z‖) + √2 * p.1 (-Real.log ‖z‖).toNNReal = _
    rw [Real.toNNReal_of_nonpos (by linarith [Real.log_nonneg (mem_out.1 hz).2.le]), h, mul_zero, add_zero]
  have hfar : ∀ v : HField, restrictField farW (Ψ v) = shift (bkO (3 / 2) (restrictField outW v)) (D (restrictField outW v)) := fun v => by
    show restrictField farW (shift _ _) = _
    rw [rest_shift far_le, bk_far]
  refine ⟨fun q => lat R q.1, fun q => lat R (F q), fun q => Ψ q.1, fun q => restrictField outW q.1,
    fun w => shift (bkO (3 / 2) w) (D w), D, fun p => Ψ (V p), mL.comp measurable_fst, mL.comp mF, mΨ.comp measurable_fst,
    mrO.comp measurable_fst, ?_, mD, mΨ.comp mV, ?_, ?_, hlat measurable_fst H1, hlat mF H2, hFi.comp mL measurable_id, fun q => hfar q.1, ?_, ?_, ?_, ?_⟩
  · refine Lib.N2_3R.measurable_fld_iff.2 fun φ => ?_
    simp only [shift_eval]
    exact ((LQGMetric.measurable_distOn_apply φ).comp (measurable_chg _ conf_out)).add (mD.mul_const _)
  · rw [show (fun p => Ψ (V p)) = Ψ ∘ V from rfl, ← Measure.map_map mΨ mV, hV, hΨ]
  · rw [show (fun q : Om => Ψ q.1) = Ψ ∘ Prod.fst from rfl, ← Measure.map_map mΨ measurable_fst, pf.map_eq, hΨ]
  · filter_upwards [hVo] with p h
    rw [hfar, hfar, h]
  · filter_upwards [hVo, hR0] with p h h0 η a u
    have e1 : mv η (Ψ (V p)) = shift (V p) (D (restrictField outW p.2.1)) := by
      rw [mv_any η (3 / 2)]
      show mv _ (shift _ _) = _
      rw [mv_shift, mv_bk, h]
    have cm : ContinuousOn (fun z => tagMean η a 1 (affChart 1 (Real.exp 1) z)) (points hWin) :=
      (cont_tagMean η _ 1).comp (conf1 _).diff.continuousOn (conf1 _).maps
    set A := D (restrictField outW p.2.1)
    have cl : ContinuousOn (fun z : ℂ => gl p.1 (ps (R p.2.1)) (Real.log ‖z‖)) (points hWin) := cont_path _
    have e2 : chg η hWin (affChart 1 (Real.exp 1)) (tagFld η a 1 (Ψ (V p)) u) =
        lat R p.2.1 + regular hWin fun z => gl p.1 (ps (R p.2.1)) (Real.log ‖z‖) + (A + (tagMean η a 1 (affChart 1 (Real.exp 1) z) + u)) := by
      show mv η (tagFld η a 1 (Ψ (V p)) u) = _
      unfold tagFld
      rw [mv_shift]
      unfold mv
      rw [S03S2.chg_add η (conf1 _) _ (cont_tagMean η _ 1)]
      rw [show chg η hWin (affChart 1 (Real.exp 1)) (Ψ (V p)) = _ from e1]
      exact add_four (lat R p.2.1) A u cl cm
    show restrictField halfUnit _ = _
    have c3 : ContinuousOn (fun z : ℂ => gl p.1 (ps (R p.2.1)) (Real.log ‖z‖) + (A + (tagMean η a 1 (affChart 1 (Real.exp 1) z) + u))) (points hWin) :=
      cl.add (continuousOn_const.add (cm.add continuousOn_const))
    rw [e2, S03S2.rest_add half_le, S03S2.rest_reg half_le (S03S2.loc_cont c3)]
    refine congrArg _ (S03S2.reg_congr fun z hz => ?_)
    have hl : Real.log ‖z‖ ≤ 0 := Real.log_nonpos (norm_nonneg _) (S11ZA.mem_ballWin.1 hz).1.le
    show R p.2.1 (max (Real.log ‖z‖) 0) + √2 * p.1 (-Real.log ‖z‖).toNNReal + _ = _
    rw [max_eq_right hl, h0]; ring
  · filter_upwards [hFg, rad_same HR H1 H2] with q ⟨g, h1, h2⟩ h3
    obtain ⟨h5, h6⟩ := h3 g h1 h2
    refine ⟨g, h1, h5, ?_⟩
    have e2 : (regular halfUnit fun z => -(R q.1 (Real.log ‖z‖))) = regular halfUnit fun z => -(R (F q) (Real.log ‖z‖)) :=
      S03S2.reg_congr fun z hz => by rw [h6 _ (Real.log_nonpos (norm_nonneg _) (S11ZA.mem_ballWin.1 hz).1.le)]
    rw [lat_half, lat_half, h2, e2]
    abel
  · intro s
    have m1 : Measurable fun V : HField => ENNReal.ofReal (Real.exp (s * D (restrictField outW V))) :=
      ((mD.comp mrO).const_mul s).exp.ennreal_ofReal
    have mP : Measurable fun G : HField => pn ρ (mv (3 / 2) G) := (measurable_pn ρ).comp (measurable_mv _)
    refine lt_of_eq_of_lt ?_ (hexp s)
    calc ∫⁻ q : Om, ENNReal.ofReal (Real.exp (s * D (restrictField outW q.1))) ∂P1
        = ∫⁻ V, ENNReal.ofReal (Real.exp (s * D (restrictField outW V))) ∂freeH := by
          conv_rhs => rw [← pf.map_eq]
          rw [lintegral_map m1 measurable_fst]
      _ = ∫⁻ G, ENNReal.ofReal (Real.exp (s * D (restrictField outW (pn ρ (mv (3 / 2) G))))) ∂freeH := by
          conv_lhs => rw [← hlaw]
          rw [lintegral_map m1 mP]
      _ = _ := lintegral_congr_ae (by
          filter_upwards [hFo] with G h
          have h1 : D (restrictField outW (pn ρ (mv (3 / 2) G))) = av ρ (mv (3 / 2) G) := by
            show (Fo _).1 = _
            rw [← h]; exact add_zero _
          rw [h1])

end CriticalFK.P433
