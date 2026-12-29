import CriticalFK.P105Lift

/-! P105: the two gauges. The maximum gauge gives the Haar factor of `sigmaD`; the first hit of
zero gives the wedge with constant `drift γ`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.Pf.S24_N7
open scoped NNReal ENNReal Real

namespace CriticalFK.P105
open CriticalFK.S05

/-- The lateral field is stationary, so a random recentering keeps the product. -/
theorem mp_lat {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ] {ν : Measure C(ℝ, ℝ)} [SFinite ν]
    {S : Ω → C(ℝ, ℝ)} (hS : MeasurePreserving S μ ν) {τ : Ω → ℝ} (hτ : Measurable τ) :
    MeasurePreserving (fun q : Ω × HField => ((S q.1, S04L4.dil hWin (τ q.1) q.2) : Lift)) (μ.prod latLaw) (ν.prod latLaw) := by
  have h1 : Measurable fun q : Ω × HField => (τ q.1, q.2) := (hτ.comp measurable_fst).prodMk measurable_snd
  have h2 : Measurable fun q : Ω × HField => S04L4.dil hWin (τ q.1) q.2 := (S04L4.measurable_dil Lat.strip).comp h1
  exact hS.skew_product (g := fun f => S04L4.dil hWin (τ f)) h2 (ae_of_all _ fun f => (S04L4.mp_dil Lat.strip (τ f)).map_eq)

/-! ## The maximum -/

theorem maxGauge_eq {l : Lift} (h : l.1 ∈ goodR) : maxGauge l = argm l.1 := by
  obtain ⟨t, h1, h2⟩ := exists_first_max h
  rw [argm_eq h h1 h2]
  have hs : sSup (range l.1) = l.1 t :=
    IsGreatest.csSup_eq ⟨mem_range_self t, by rintro _ ⟨u, rfl⟩; exact h1 u⟩
  unfold maxGauge
  rw [hs]
  exact IsLeast.csInf_eq ⟨rfl, fun u hu => not_lt.1 fun hlt => (h2 u hlt).ne hu⟩

theorem ae_good_radD {a : ℝ} (ha : 0 < a) : ∀ᵐ X ∂radD a, X ∈ goodR := by
  rw [radD_eq ha]
  exact Measure.ae_smul_measure (ae_goodR ha (S03TWN.n7Split a ha)) _

theorem argLaw_radD {a : ℝ} (ha : 0 < a) : argLaw (radD a) = ENNReal.ofReal a • beadRad a := by
  rw [← argLaw_eq_bead ha (S03TWN.n7Split a ha), radD_eq ha]
  unfold argLaw
  rw [Measure.restrict_smul, Measure.map_smul _ meas_atMax.aemeasurable]

instance (Λ : Measure C(ℝ, ℝ)) [SFinite Λ] : SFinite (argLaw Λ) := by unfold argLaw; infer_instance

theorem ae_fst {μ : Measure C(ℝ, ℝ)} [SFinite μ] {p : C(ℝ, ℝ) → Prop} (h : ∀ᵐ X ∂μ, p X) : ∀ᵐ l ∂μ.prod latLaw, p l.1 :=
  Measure.quasiMeasurePreserving_fst.ae h

theorem diskQuotient_eq {γ : ℝ} (hγ : Subcritical γ) :
    S05.diskQuotient γ = (argLaw (radD (S05.drift γ))).prod latLaw := by
  set a := S05.drift γ
  have hg : ∀ᵐ l ∂(radD a).prod latLaw, l.1 ∈ goodR := ae_fst (ae_good_radD (drift_pos hγ))
  have h1 : ({l : Lift | maxGauge l ∈ Ico 0 1} : Set Lift) =ᵐ[(radD a).prod latLaw] (argm ⁻¹' Ico 0 1) ×ˢ (univ : Set HField) := by
    filter_upwards [hg] with l hl
    refine propext ?_
    show maxGauge l ∈ Ico (0:ℝ) 1 ↔ l ∈ (argm ⁻¹' Ico 0 1) ×ˢ (univ : Set HField)
    rw [maxGauge_eq hl]; simp
  unfold S05.diskQuotient
  rw [sigmaD_eq, Measure.restrict_congr_set h1, ← Measure.prod_restrict, Measure.restrict_univ]
  have hS : MeasurePreserving (fun X : C(ℝ, ℝ) => shiftC (argm X) X) ((radD a).restrict (argm ⁻¹' Ico 0 1)) (argLaw (radD a)) :=
    ⟨meas_atMax, rfl⟩
  rw [← (mp_lat hS meas_argm).map_eq]
  refine Measure.map_congr ?_
  filter_upwards [ae_fst (ae_restrict_of_ae (s := argm ⁻¹' Ico 0 1) (ae_good_radD (drift_pos hγ)))] with l hl
  show translateLift (maxGauge l) l = _
  rw [maxGauge_eq hl, translate_eq]

theorem haar {γ : ℝ} (hγ : Subcritical γ) :
    ((S05.diskQuotient γ).prod volume).map (fun p : Lift × ℝ => translateLift p.2 p.1) = S05.sigmaD γ := by
  set a := S05.drift γ
  have ha : 0 < a := drift_pos hγ
  rw [diskQuotient_eq hγ, sigmaD_eq]
  have h1 := S04B2.mp_rearr (argLaw (radD a)) latLaw (volume : Measure ℝ)
  have h2 : MeasurePreserving (fun p : C(ℝ, ℝ) × ℝ => shiftC p.2 p.1) ((argLaw (radD a)).prod volume) (radD a) :=
    ⟨meas_shiftP, split_argmax (radD_shift ha) (ae_good_radD ha)⟩
  exact ((mp_lat h2 measurable_snd).comp h1).map_eq

/-! ## The first hit of zero -/

/-- A measurable version of the first hit of `[0, ∞)`. -/
def fhit (X : C(ℝ, ℝ)) : ℝ := (⨆ c : ℚ, if supLe c X < 0 then ((c : ℝ) : EReal) else ⊥).toReal

theorem meas_fhit : Measurable fhit := by
  have h2 (c : ℚ) : Measurable (supLe c) := Measurable.iSup fun q => meas_evalE _
  refine measurable_ereal_toReal.comp (Measurable.iSup fun c => ?_)
  exact Measurable.ite (measurableSet_lt (h2 c) measurable_const) measurable_const measurable_const

/-- Paths which are negative before `t`, zero at `t`, and bounded away from zero at `-∞`. -/
structure HitsAt (X : C(ℝ, ℝ)) (t : ℝ) : Prop where
  neg : ∀ x < t, X x < 0
  zero : X t = 0
  bot : Tendsto X atBot atBot

theorem HitsAt.shift {X : C(ℝ, ℝ)} {t : ℝ} (h : HitsAt X t) (u : ℝ) : HitsAt (shiftC u X) (t - u) :=
  ⟨fun x hx => h.neg (x + u) (by linarith), by show X (t - u + u) = 0; rw [sub_add_cancel, h.zero],
    h.bot.comp (tendsto_atBot_add_const_right _ u tendsto_id)⟩

theorem HitsAt.supLe_iff {X : C(ℝ, ℝ)} {t : ℝ} (h : HitsAt X t) (c : ℚ) : supLe c X < 0 ↔ (c : ℝ) < t := by
  constructor
  · intro hc
    by_contra hn
    have := le_supLe X (not_lt.1 hn)
    rw [h.zero] at this
    exact absurd (lt_of_le_of_lt this hc) (lt_irrefl _)
  · intro hc
    obtain ⟨B, hB⟩ := eventually_atBot.1 (h.bot.eventually (eventually_le_atBot (-1 : ℝ)))
    obtain ⟨t1, ht1, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (min_le_right B (c : ℝ))) X.continuous.continuousOn
    have hle : supLe c X ≤ ((max (X t1) (-1) : ℝ) : EReal) := by
      refine iSup_le fun q => EReal.coe_le_coe_iff.2 ?_
      have hq : ((q.1 : ℚ) : ℝ) ≤ c := by exact_mod_cast q.2
      by_cases hqB : min B (c : ℝ) ≤ (q.1 : ℝ)
      · exact (hmax ⟨hqB, hq⟩ : X _ ≤ X t1).trans (le_max_left _ _)
      · exact (hB _ ((le_of_lt (not_le.1 hqB)).trans (min_le_left _ _))).trans (le_max_right _ _)
    refine hle.trans_lt ?_
    rw [← EReal.coe_zero, EReal.coe_lt_coe_iff]
    exact max_lt (h.neg t1 (lt_of_le_of_lt ht1.2 hc)) (by norm_num)

theorem HitsAt.fhit_eq {X : C(ℝ, ℝ)} {t : ℝ} (h : HitsAt X t) : fhit X = t := by
  have : (⨆ c : ℚ, if supLe c X < 0 then ((c : ℝ) : EReal) else ⊥) = (t : EReal) := by
    refine le_antisymm (iSup_le fun c => ?_) ?_
    · split_ifs with hc
      · exact EReal.coe_le_coe_iff.2 ((h.supLe_iff c).1 hc).le
      · exact bot_le
    · refine le_of_forall_lt_imp_le_of_dense fun x hx => ?_
      obtain ⟨c, hc1, hc2⟩ := EReal.exists_rat_btwn_of_lt hx
      refine hc1.le.trans ((le_of_eq ?_).trans (le_iSup _ c))
      rw [ite_eq_left ((h.supLe_iff c).2 (EReal.coe_lt_coe_iff.1 hc2))]
  unfold fhit
  rw [this, EReal.toReal_coe]

theorem HitsAt.gauge {l : Lift} {t : ℝ} (h : HitsAt l.1 t) : firstHitGauge 0 l = t :=
  IsLeast.csInf_eq ⟨h.zero.ge, fun u hu => not_lt.1 fun hlt => absurd (h.neg u hlt) (not_lt.2 hu)⟩

theorem ae_hits_up {a : ℝ} (ha : 0 < a) : ∀ᵐ Y ∂up a, HitsAt Y 0 := by
  filter_upwards [ae_up ha, S04L4.ae_radF (v := 2) two_pos ha.le] with Y hY hg
  refine ⟨hY.2.1, hY.2.2.1, ?_⟩
  have h1 : Tendsto (fun x : ℝ => -(S04L4.halves Y).2 (-x).toNNReal) atBot atBot :=
    tendsto_neg_atTop_atBot.comp (hg.2.top.comp (tendsto_real_toNNReal_atTop.comp tendsto_neg_atBot_atTop))
  refine h1.congr' ?_
  filter_upwards [eventually_le_atBot (0:ℝ)] with x hx
  conv_rhs => rw [hg.1]
  exact (S04L4.two_nonpos (p := (S04L4.halves Y).1) (r := (S04L4.halves Y).2) hg.2.p0 hx).symm

/-- The measurable event on which the first hit is read by `fhit`. -/
def hitGood : Set C(ℝ, ℝ) := {X | X (fhit X) = 0} ∩ ⋂ c : ℚ, ({X | fhit X ≤ c} ∪ {X | supLe c X < 0})

theorem meas_hitGood : MeasurableSet hitGood := by
  have h1 : Measurable fun X : C(ℝ, ℝ) => X (fhit X) :=
    (continuous_eval (X := ℝ) (Y := ℝ)).measurable.comp (measurable_id.prodMk meas_fhit)
  have h2 (c : ℚ) : Measurable (supLe c) := Measurable.iSup fun q => meas_evalE _
  exact (h1 (measurableSet_singleton 0)).inter (MeasurableSet.iInter fun c =>
    (measurableSet_le meas_fhit measurable_const).union (measurableSet_lt (h2 c) measurable_const))

theorem HitsAt.good {X : C(ℝ, ℝ)} {t : ℝ} (h : HitsAt X t) : X ∈ hitGood := by
  refine ⟨by show X (fhit X) = 0; rw [h.fhit_eq, h.zero], mem_iInter.2 fun c => ?_⟩
  rcases le_or_gt t c with hc | hc
  · left; show fhit X ≤ c; rwa [h.fhit_eq]
  · right; exact (h.supLe_iff c).2 hc

theorem gauge_good {l : Lift} (h : l.1 ∈ hitGood) : firstHitGauge 0 l = fhit l.1 := by
  refine IsLeast.csInf_eq ⟨(show l.1 (fhit l.1) = 0 from h.1).ge, fun u hu => not_lt.1 fun hlt => ?_⟩
  obtain ⟨c, h1, h2⟩ := exists_rat_btwn hlt
  rcases mem_iInter.1 h.2 c with h3 | h3
  · exact absurd (show fhit l.1 ≤ c from h3) (not_le.2 h2)
  · have h4 := (le_supLe l.1 h1.le).trans_lt h3
    rw [← EReal.coe_zero, EReal.coe_lt_coe_iff] at h4
    exact absurd h4 (not_lt.2 hu)

theorem ae_hitGood {a : ℝ} (ha : 0 < a) : ∀ᵐ X ∂radW a, X ∈ hitGood := by
  rw [radW_eq ha]
  refine Measure.ae_smul_measure ?_ _
  refine (ae_map_iff (p := fun X => X ∈ hitGood) meas_shiftP.aemeasurable meas_hitGood).2 ?_
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := up a) (ν := volume)).ae (ae_hits_up ha)] with q hq
  exact (hq.shift q.2).good

theorem meas_atHit : Measurable fun X : C(ℝ, ℝ) => shiftC (fhit X) X := meas_shift2.comp (meas_fhit.prodMk measurable_id)

/-- The radial paths seen from the first hit of zero. -/
theorem hit_law {a : ℝ} (ha : 0 < a) :
    ((radW a).restrict (fhit ⁻¹' Ico 0 1)).map (fun X => shiftC (fhit X) X) = ENNReal.ofReal a • up a := by
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  have hI : MeasurableSet (fhit ⁻¹' Ico (0:ℝ) 1) := meas_fhit measurableSet_Ico
  have hm : Measurable ((fhit ⁻¹' Ico (0:ℝ) 1).indicator fun X => F (shiftC (fhit X) X)) := (hF.comp meas_atHit).indicator hI
  rw [lintegral_map hF meas_atHit, ← lintegral_indicator hI, radW_eq ha, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_orb hm]
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [ae_hits_up ha] with Y hY
  have e : ∀ u : ℝ, (fhit ⁻¹' Ico (0:ℝ) 1).indicator (fun X => F (shiftC (fhit X) X)) (shiftC u Y)
      = (Ioc (-1:ℝ) 0).indicator (fun _ => F Y) u := by
    intro u
    have h1 : fhit (shiftC u Y) = -u := by rw [(hY.shift u).fhit_eq, zero_sub]
    have h2 : shiftC (fhit (shiftC u Y)) (shiftC u Y) = Y := by rw [h1, shiftC_shiftC, neg_add_cancel, shiftC_zero]
    have h3 : shiftC u Y ∈ fhit ⁻¹' Ico (0:ℝ) 1 ↔ u ∈ Ioc (-1:ℝ) 0 := by
      rw [mem_preimage, h1, mem_Ico, mem_Ioc]
      constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith
    by_cases h : u ∈ Ioc (-1:ℝ) 0
    · rw [indicator_of_mem h, indicator_of_mem (h3.2 h), h2]
    · rw [indicator_of_notMem h, indicator_of_notMem fun h' => h (h3.1 h')]
  unfold orb
  simp only [e]
  rw [lintegral_indicator measurableSet_Ioc, setLIntegral_const, Real.volume_Ioc]
  simp

/-- The strip field of the weight-two wedge, as a lift field. -/
theorem wedge_field {γ : ℝ} (hγ : Subcritical γ) :
    ((up (S05.drift γ)).prod latLaw).map liftField = wedgeFieldLaw γ := by
  set a := S05.drift γ with ha
  have hw : wedgeDrift γ 2 = a := wedge_drift hγ.1
  have h1 := S04L4.firstHit_law γ Lat.strip a
  unfold wedgeFieldLaw thickField
  rw [hw]
  have h2 : (fieldSample hWin latH).map (fun p => radField γ (firstHit 2 a p.1) p.2) =
      ((up a).prod latLaw).map (S04L4.fieldOf γ) := h1.2
  rw [h2, Measure.map_map (measurable_chg γ S06O2.conf_exp) (S04L4.measurable_fieldOf γ)]
  refine Measure.map_congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (S04L4.ae_tme_F (v := 2) two_pos.le a)] with q hq
  show liftField q = chg γ quantumStrip Complex.exp (S04L4.fieldOf γ q)
  unfold S04L4.fieldOf
  rw [ite_eq_left hq, chg_rad]

theorem wedge_gauge {γ : ℝ} (hγ : Subcritical γ) :
    ((S05.sigmaW γ).restrict {l | firstHitGauge 0 l ∈ Ico 0 1}).map
      (fun l => liftField (translateLift (firstHitGauge 0 l) l)) = ENNReal.ofReal (S05.drift γ) • wedgeFieldLaw γ := by
  set a := S05.drift γ with haa
  have ha : 0 < a := drift_pos hγ
  have hg : ∀ᵐ l ∂(radW a).prod latLaw, l.1 ∈ hitGood := ae_fst (ae_hitGood ha)
  have h1 : ({l : Lift | firstHitGauge 0 l ∈ Ico 0 1} : Set Lift) =ᵐ[(radW a).prod latLaw] (fhit ⁻¹' Ico 0 1) ×ˢ (univ : Set HField) := by
    filter_upwards [hg] with l hl
    refine propext ?_
    show firstHitGauge 0 l ∈ Ico (0:ℝ) 1 ↔ l ∈ (fhit ⁻¹' Ico 0 1) ×ˢ (univ : Set HField)
    rw [gauge_good hl]; simp
  rw [sigmaW_eq, Measure.restrict_congr_set h1, ← Measure.prod_restrict, Measure.restrict_univ]
  have hS : MeasurePreserving (fun X : C(ℝ, ℝ) => shiftC (fhit X) X) ((radW a).restrict (fhit ⁻¹' Ico 0 1)) (ENNReal.ofReal a • up a) :=
    ⟨meas_atHit, hit_law ha⟩
  have hL := mp_lat hS meas_fhit
  have h2 : (fun l : Lift => liftField (translateLift (firstHitGauge 0 l) l)) =ᵐ[((radW a).restrict (fhit ⁻¹' Ico 0 1)).prod latLaw]
      liftField ∘ fun q : C(ℝ, ℝ) × HField => ((shiftC (fhit q.1) q.1, S04L4.dil hWin (fhit q.1) q.2) : Lift) := by
    filter_upwards [ae_fst (ae_restrict_of_ae (s := fhit ⁻¹' Ico 0 1) (ae_hitGood ha))] with l hl
    show liftField (translateLift (firstHitGauge 0 l) l) = _
    rw [gauge_good hl, translate_eq]; rfl
  rw [Measure.map_congr h2, ← Measure.map_map meas_liftField hL.measurable, hL.map_eq, Measure.prod_smul_left,
    Measure.map_smul _ meas_liftField.aemeasurable, wedge_field hγ]

end CriticalFK.P105
