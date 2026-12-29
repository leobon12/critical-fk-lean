import CriticalFK.P757Det
import CriticalFK.P757StopOn
import CriticalFK.P471Plan
import CriticalFK.P475NearGood
import CriticalFK.P471Exact

/-! P757: **`P471.Gap8`**: the law of the remaining disk and of the selected jump disks given the past, for every split, from the splits of the
statement `Q14_times`: near labels `v n ↓ u` on one sample space. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped ENNReal NNReal BoundedContinuousFunction
namespace CriticalFK.P757
open S05 P471
open S44 (cutLaw levelLaw critLaw CritMap_exists CriticalReadout_measurable Q13_transport Q13_dense Q15_path Q14_times Q17_approach Q17_clock LabelSequence)
open S07 (CutSample cutReadout branchPath MatchedJumps CornerRegular MarkedPastLaw cornerLaw)
open P104 (pay ker jInt Selected Tests ctest measurable_len pay_ae)
open LQGMetric (CoordJ)

/-- The exploration of a sample. -/
abbrev Rd (p : CutSample) : E := pinchRun 2 p.1 p.2

section Transfer
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {n : ℕ} {t : ℝ≥0} {F : MarkedD → ℝ≥0∞} {G : Fin n → S05.D → ℝ≥0∞}

theorem lhs_meas (T : Tests 2 F G) {pick : E → Fin n → ℝ≥0 × Bool} (hp : Measurable pick) {P : Measure E} :
    AEMeasurable (fun e => postValue e t F * pay G pick e) P := (P104.measurable_post t T.mF).aemeasurable.mul (pay_ae T.mG hp.aemeasurable)
theorem rhs_meas (T : Tests 2 F G) {pick : E → Fin n → ℝ≥0 × Bool} (hp : Measurable pick) {P : Measure E} :
    AEMeasurable (fun e => jInt 2 F (e.lengths.val t) * ker 2 G pick e) P :=
  (((jInt_meas T.mF).comp (measurable_len t)).mul (measurable_ker T.mG hp)).aemeasurable

/-- From the samples to the records. -/
theorem detFac_of {X : Ω → E} (hX : AEMeasurable X ν) (T : Tests 2 F G) (h : DetOn ν X t F G) : DetFac (ν.map X) t F G := by
  intro pick hp hi A hA hsel
  have mA := P104.lengthPast_le t _ hA
  have mp : Measurable pick := hp.mono (P104.lengthPast_le t) le_rfl
  have e1 := (P104.setLIntegral_map_ae hX (mA.nullMeasurableSet (μ := ν.map X)) (lhs_meas (t := t) T mp)).2
  have e2 := (P104.setLIntegral_map_ae hX (mA.nullMeasurableSet (μ := ν.map X)) (rhs_meas (t := t) T mp)).2
  exact e1.trans ((h pick hp hi A hA (ae_of_ae_map hX hsel)).trans e2.symm)

/-- From the law of the samples to a common sample space. -/
theorem det_pull {Y : Type} [MeasurableSpace Y] {L : Ω → Y} (hL : Measurable L) {R : Y → E} (hR : AEMeasurable R (ν.map L)) (T : Tests 2 F G)
    (H : MarkedFactorizationOn 2 (ν.map L) R (fun _ => t) (lengthPast t)) : DetOn ν (fun w => R (L w)) t F G := by
  intro pick hp hi A hA hsel
  have mA := P104.lengthPast_le t _ hA
  have mp : Measurable pick := hp.mono (P104.lengthPast_le t) le_rfl
  have hX : AEMeasurable (fun w => R (L w)) ν := hR.comp_measurable hL
  have h1 := P104.selected_ae hX (τ := fun _ => t) aemeasurable_const mp.aemeasurable mA.nullMeasurableSet hsel
  have e0 : (ν.map L).map R = ν.map fun w => R (L w) := AEMeasurable.map_map_of_aemeasurable hR hL.aemeasurable
  rw [← e0] at h1
  have h := H n pick hp hi F T.mF T.iF T.bF G T.mG T.iG T.bG A hA (ae_of_ae_map hR h1)
  have nA : NullMeasurableSet (R ⁻¹' A) (ν.map L) := hR.nullMeasurableSet_preimage mA
  have e1 := (P104.setLIntegral_map_ae hL.aemeasurable nA ((lhs_meas (t := t) T mp).comp_aemeasurable hR)).2
  have e2 := (P104.setLIntegral_map_ae hL.aemeasurable nA ((rhs_meas (t := t) T mp).comp_aemeasurable hR)).2
  exact e1.symm.trans (Eq.trans h e2)

end Transfer

/-! ### One split and its near splits -/

theorem explore_ae {z : ℝ × ℝ} (h : AEMeasurable (cutReadout 2) (cutLaw z)) : AEMeasurable Rd (cutLaw z) := P231.measurable_explore.comp_aemeasurable h

/-- The mass of the samples alive at `t` with total length more than `η`, by the corner law. -/
theorem mass_eq {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {L : Ω → CutSample} (hL : Measurable L) {z : ℝ × ℝ} (h1 : ν.map L = cutLaw z)
    (hm : AEMeasurable (cutReadout 2) (cutLaw z)) (h2 : (cutLaw z).map (fun p => branchPath (cutReadout 2 p)) = cornerLaw z) (t : ℝ≥0) (η : ℝ) :
    ν ((fun w => Rd (L w)) ⁻¹' Alive t η) = cornerLaw z (live t η) := by
  have mb : AEMeasurable (fun p => branchPath (cutReadout 2 p)) (cutLaw z) := S07.measurable_branchPath.comp_aemeasurable hm
  rw [← h2, Measure.map_apply_of_aemeasurable mb measurable_live]
  have e : (fun p => branchPath (cutReadout 2 p)) ⁻¹' live t η = Rd ⁻¹' Alive t η := rfl
  rw [e]
  have nA : NullMeasurableSet (Rd ⁻¹' Alive t η) (ν.map L) := by
    rw [h1]; exact (explore_ae hm).nullMeasurableSet_preimage (measurable_alive t η)
  rw [← h1, Measure.map_apply₀ hL.aemeasurable nA]
  rfl

/-- The hypotheses of the gap. -/
structure Hyp : Prop where
  len : AllLengthLaws
  crit : CritMap_exists
  read : CriticalReadout_measurable
  trans : Q13_transport
  dense : Q13_dense
  path : Q15_path
  times : Q14_times
  appr : Q17_approach
  clock : Q17_clock

theorem prob_cut {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) : IsProbabilityMeasure (cutLaw z) := by
  have := J_probability hz
  have := S44.critLaw_prob
  show IsProbabilityMeasure ((S05.J 2 z).prod critLaw)
  infer_instance

/-- **Every deterministic time, for the continuous tests.** -/
theorem det_time (H : Hyp) {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) (t : ℝ≥0) (n : ℕ) (Φ : (CoordJ → ℝ) →ᵇ ℝ≥0) (G : Fin n → S05.D → ℝ≥0∞)
    (T : Tests 2 (ctest 2 Φ) G) : DetFac ((cutLaw z).map Rd) t (ctest 2 Φ) G := by
  obtain ⟨s, u, hs, hu, rfl⟩ : ∃ s u : ℝ, 0 < s ∧ u ∈ Ioo (0 : ℝ) 1 ∧ z = (s * u, s * (1 - u)) := by
    have h0 : 0 < z.1 + z.2 := add_pos hz.1 hz.2
    have h1 : (z.1 + z.2) * (z.1 / (z.1 + z.2)) = z.1 := mul_div_cancel₀ _ h0.ne'
    refine ⟨z.1 + z.2, z.1 / (z.1 + z.2), h0, ⟨div_pos hz.1 h0, (div_lt_one h0).2 (lt_add_of_pos_right _ hz.2)⟩, Prod.ext h1.symm ?_⟩
    show z.2 = (z.1 + z.2) * (1 - z.1 / (z.1 + z.2))
    rw [mul_sub, h1]; ring
  obtain ⟨v, hv, hgood⟩ := forSplits_sequence (R := fun z => ((cutLaw z).map (fun p => branchPath (cutReadout 2 p)) = cornerLaw z ∧
      ∀ᵐ p ∂cutLaw z, CornerRegular (branchPath (cutReadout 2 p)) ∧ S07.Polarity (branchPath (cutReadout 2 p)) ∧ MatchedJumps (cutReadout 2 p) ∧
        S07.IntrinsicClock (branchPath (cutReadout 2 p))) ∧ MarkedPastLaw (cutLaw z) (cutReadout 2))
    (fun s hs => (H.path s hs).and (H.times s hs)) hs hu
  have hv' := hv.2
  rw [ae_dirac_eq] at hv'
  have hvs : ∀ k, v k ∈ Ioo (0 : ℝ) 1 := fun k => ⟨(hv'.2.2.2.1 k).1, (hv'.2.2.2.1 k).2.1⟩
  have hlim : Tendsto v atTop (𝓝 u) := hv'.2.2.2.2
  have hzk : ∀ k, (s * v k, s * (1 - v k)) ∈ F04.positiveQuadrant := fun k => ⟨mul_pos hs (hvs k).1, mul_pos hs (sub_pos.2 (hvs k).2)⟩
  set ν := (K 2 s).prod (levelLaw 0) with hν
  have g1 : IsProbabilityMeasure (K 2 s) := K_probability hs
  have g0 : IsProbabilityMeasure (levelLaw 0) := P202.isProbability_gff Lib.N31_1Fin.dwin_adm 0
  have mL := fun r => measurable_labelSample H.trans 0 r
  have e0 : ν.map (labelSample 0 u) = cutLaw (s * u, s * (1 - u)) := fixed_sample_map H.trans hs hu 0
  have ek : ∀ k, ν.map (labelSample 0 (v k)) = cutLaw (s * v k, s * (1 - v k)) := fun k => fixed_sample_map H.trans hs (hvs k) 0
  have hfin : IsFiniteMeasure ν := by
    show IsFiniteMeasure ((K 2 s).prod (levelLaw 0))
    infer_instance
  have hR := explore_ae (H.read _ hz).1
  have hRk := fun k => explore_ae (H.read _ (hzk k)).1
  have mX : AEMeasurable (fun w => Rd (labelSample 0 u w)) ν := (show AEMeasurable Rd (ν.map _) by rw [e0]; exact hR).comp_measurable (mL u)
  have mXk : ∀ k, AEMeasurable (fun w => Rd (labelSample 0 (v k) w)) ν := fun k =>
    (show AEMeasurable Rd (ν.map _) by rw [ek k]; exact hRk k).comp_measurable (mL (v k))
  -- the facts on each sample
  have f1 := fixed_sample_ae H.trans hs hu 0 (P475.clock_at H.clock hz)
  have f2 : ∀ᵐ w ∂ν, ∀ k, CornerRegular (branchPath (cutReadout 2 (labelSample 0 (v k) w))) ∧ MatchedJumps (cutReadout 2 (labelSample 0 (v k) w)) :=
    ae_all_iff.2 fun k => fixed_sample_ae H.trans hs (hvs k) 0
      (R := fun p => CornerRegular (branchPath (cutReadout 2 p)) ∧ MatchedJumps (cutReadout 2 p)) ((hgood k).2.1.2.mono fun p hp => ⟨hp.1, hp.2.2.1⟩)
  have fine : ∀ {r : ℝ}, r ∈ Ioo (0 : ℝ) 1 → ∀ᵐ w ∂ν, P100.Fine2 (labelSample 0 r w).2 := fun {r} hr => by
    have := J_probability (z := (s * r, s * (1 - r))) ⟨mul_pos hs hr.1, mul_pos hs (sub_pos.2 hr.2)⟩
    have := S44.critLaw_prob
    exact fixed_sample_ae H.trans hs hr 0 (Measure.quasiMeasurePreserving_snd.ae (S44.critLaw_fine H.crit))
  have f3 := fine hu
  have f4 : ∀ᵐ w ∂ν, ∀ k, P100.Fine2 (labelSample 0 (v k) w).2 := ae_all_iff.2 fun k => fine (hvs k)
  have f5 := fixed_marks hs hu 0
  have f6 : ∀ᵐ w ∂ν, ∀ k, P112.Marks (labelSample 0 (v k) w).1 := ae_all_iff.2 fun k => fixed_marks hs (hvs k) 0
  have f7 := fixed_sequence_clock H.appr H.trans hv 0
  have f8 := fixed_clock_regular H.crit H.dense H.path H.appr H.trans hs hu 0
  have f9 := fixed_local_shift H.crit H.dense H.path H.appr H.trans hs hu hv (fun k => ⟨(hgood k).1, (hgood k).2.1.2.mono fun p hp => hp.1⟩) 0
  have f10 : ∀ᵐ w ∂ν, P158.Fine w.1.1 := Measure.quasiMeasurePreserving_fst.ae (P158.K_fine hs)
  have f11 : ∀ᵐ w ∂ν, Tendsto (fun k => (labelSample 0 (v k) w).1.2) atTop (𝓝 (labelSample 0 u w).1.2) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (K_parent_boundary hs)] with w hw
    exact ((P91.label_cont hs hw.2.2.1 hw.2.2.2).tendsto u).comp hlim
  let δ : ℕ → Split := fun k => (s * (v k - u), -(s * (v k - u)))
  have shift : ∀ᵐ w ∂ν, ∀ T : ℝ≥0, Survives (Rd (labelSample 0 u w)) T → ∀ᶠ k in atTop, ∀ r ≤ T,
      (Rd (labelSample 0 (v k) w)).lengths.val r = (Rd (labelSample 0 u w)).lengths.val r + δ k := by
    filter_upwards [f1, f9] with w a1 a2 T hT
    filter_upwards [a2 T hT] with k hk r hr
    have hrs : (r : ℝ≥0∞) < duration 2 (labelSample 0 u w).1 (labelSample 0 u w).2 := (ENNReal.coe_le_coe.2 hr).trans_lt hT
    rw [hk r hr, stored_sample a1.1 hrs]
    exact Prod.ext rfl (sub_eq_add_neg _ _)
  have N : Near ν (fun w => Rd (labelSample 0 u w)) (fun k w => Rd (labelSample 0 (v k) w)) δ t := by
    refine ⟨mX, mXk, ?_, ?_, ?_, ?_, shift.mono fun w hw => hw t, ?_, ?_⟩
    · have h1 : Tendsto (fun k => s * (v k - u)) atTop (𝓝 0) := by simpa using (hlim.sub_const u).const_mul s
      have h2 := h1.prodMk_nhds h1.neg
      rw [neg_zero] at h2; exact h2
    · exact f1.mono fun w hw ht => hw.1.2.2.2.1 t ht
    · refine f1.mono fun w hw ht => ?_
      by_contra hn
      have h0 : (Rd (labelSample 0 u w)).lengths.val t = 0 := hw.1.2.2.2.2.2.1 t (not_lt.1 hn)
      rw [h0] at ht; exact lt_irrefl (0 : ℝ) ht.1
    · refine f2.mono fun w hw k ht => ?_
      by_contra hn
      have h0 : (Rd (labelSample 0 (v k) w)).lengths.val t = 0 := (hw k).1.2.2.2.2.2.1 t (not_lt.1 hn)
      rw [h0] at ht; exact lt_irrefl (0 : ℝ) ht.1
    · filter_upwards [f1, f2, f3, f5, f7, f8, shift] with w a1 a2 a3 a5 a7 a8 a9 ht
      obtain ⟨S, hS⟩ := clock_above ht
      filter_upwards [a7 S, a9 t ht] with k hk b9 r i hr0 hr hj G'
      obtain ⟨K, hK⟩ := hk
      exact payload_eq K a5 a3.fair rfl hK a8.2.1 a8.2.2 a1.2 a1.1 (a2 k).2 hS b9 hr0 hr hj G'
    · intro η hη
      rw [mass_eq (mL u) e0 (H.read _ hz).1 (H.len _ hz)]
      simp only [fun k => mass_eq (mL (v k)) (ek k) (H.read _ (hzk k)).1 (hgood k).2.1.1]
      refine live_tendsto hz hzk (fun k => by show s * v k + s * (1 - v k) = s * u + s * (1 - u); ring) ?_ hη
      exact (hlim.const_mul s).prodMk_nhds ((hlim.const_sub 1).const_mul s)
  have hF : ∀ᵐ w ∂ν, Survives (Rd (labelSample 0 u w)) t →
      Tendsto (fun k => postValue (Rd (labelSample 0 (v k) w)) t (ctest 2 Φ)) atTop (𝓝 (postValue (Rd (labelSample 0 u w)) t (ctest 2 Φ))) := by
    filter_upwards [f3, f4, f5, f6, f7, f10, f11] with w a3 a4 a5 a6 a7 a10 a11 ht
    obtain ⟨S, hS⟩ := clock_above ht
    exact near_post a5 a3 a10 a6 a4 (fun _ => rfl) a11 hS (a7 S) Φ
  have D := det_limit N T hF (P470.jInt_cont Φ) fun k => by
    refine det_pull (mL (v k)) (R := Rd) (by rw [ek k]; exact hRk k) T ?_
    rw [ek k]; exact (hgood k).2.2.1 t
  have h := detFac_of mX T D
  have e : (cutLaw (s * u, s * (1 - u))).map Rd = ν.map fun w => Rd (labelSample 0 u w) := by
    rw [← e0]
    exact AEMeasurable.map_map_of_aemeasurable (by rw [e0]; exact hR) (mL u).aemeasurable
  rw [e]; exact h

theorem good_ae (H : Hyp) {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) : ∀ᵐ p ∂cutLaw z, Good p := by
  have := J_probability hz
  have := S44.critLaw_prob
  have h1 : ∀ᵐ p ∂cutLaw z, P112.Marks p.1 ∧ P158.Fine p.1.1.1 := Measure.quasiMeasurePreserving_fst.ae (J_marks_fine hz)
  have h2 : ∀ᵐ p ∂cutLaw z, P100.Fine2 p.2 := Measure.quasiMeasurePreserving_snd.ae (S44.critLaw_fine H.crit)
  filter_upwards [h1, h2, P475.clock_at H.clock hz] with p a1 a2 a3
  exact ⟨a1.1, a2, a1.2, a3.1.2.2.2.1, fun t ht => a3.1.2.2.2.2.2.1 t (not_lt.1 ht)⟩

theorem past_law (H : Hyp) {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) : MarkedPastLaw (cutLaw z) (cutReadout 2) := by
  have := prob_cut hz
  have key : ∀ τ : E → ℝ≥0, IsLengthStop τ → ((∃ t, ∀ e, τ e = t) ∨ ∀ᵐ p ∂cutLaw z, Survives (cutReadout 2 p).exploration (τ (cutReadout 2 p).exploration) →
        SelectedJump (cutReadout 2 p).exploration (τ (cutReadout 2 p).exploration)) →
      MarkedFactorizationOn 2 (cutLaw z) (fun p => (cutReadout 2 p).exploration) τ (lengthStopPast τ) := fun τ hτ hsel =>
    stopping_core (explore_ae (H.read z hz).1) (good_ae H hz) (fun t n Φ G T => det_time H hz t n Φ G T) hτ
      ((exact_times H.crit H.read H.trans H.dense H.path H.times H.appr H.clock hz (lengthStop_measurable hτ) hsel).mono fun _ h ht => h.split ht)
  exact ⟨fun t => on_mono (past_le t) (key _ (const_stop t) (Or.inl ⟨t, fun _ => rfl⟩)), fun τ hτ hsel => key τ hτ (Or.inr hsel)⟩

/-- **`P471.Gap8`.** -/
theorem Gap8_of : CriticalFK.P471.Gap8 := fun h1 h2 h3 h4 h5 h6 h7 h8 h9 _ hz => past_law ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ hz

#print axioms Gap8_of
end CriticalFK.P757
