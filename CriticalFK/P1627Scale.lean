import CriticalFK.P1627Local
import CriticalFK.P1627Read
import CriticalFK.P784

/-! P1627: away from `0, 1, 1/a` the scaling by `a` keeps the null sets of the sphere with a random height. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1627
open ST2 MoT

abbrev cube (s : State) : Measure Tri := (ar s).prod ((ar s).prod (ar s))

theorem ar_prob' : ∀ᵐ w ∂stateLaw, IsProbabilityMeasure (ar w.1) :=
  (Measure.quasiMeasurePreserving_fst (μ := (Pcrit : Measure State)) (ν := gaussianReal 0 1)).ae ar_prob

theorem ar_eq' : ∀ᵐ w ∂stateLaw, (ar w.1).map pt = (w.1.2 : Measure Sphere) :=
  (Measure.quasiMeasurePreserving_fst (μ := (Pcrit : Measure State)) (ν := gaussianReal 0 1)).ae ar_eq

theorem three_eq {s : State} [IsProbabilityMeasure (ar s)] (h : (ar s).map pt = (s.2 : Measure Sphere)) :
    threeAreaMarks (s.2 : Measure Sphere) = (cube s).map mk := by
  have mp := P49.measurable_pt
  rw [threeAreaMarks, ← h, Measure.map_prod_map _ _ mp mp, Measure.map_prod_map _ _ mp (mp.prodMap mp),
    Measure.map_map P11.measurable_triple (mp.prodMap (mp.prodMap mp))]
  rfl

/-- Marks on the sphere against triples of area points in the plane. -/
theorem three_iff {G : Set ((State × Mk) × ℝ)} (hG : MeasurableSet G) :
    (∀ᵐ w ∂stateLaw, ∀ᵐ p ∂threeAreaMarks (w.1.2 : Measure Sphere), ((w.1, p), w.2) ∈ G) ↔
      ∀ᵐ w ∂stateLaw, ∀ᵐ q ∂cube w.1, ((w.1, mk q), w.2) ∈ G := by
  refine eventually_congr ?_
  filter_upwards [ar_prob', ar_eq'] with w h1 h2
  rw [three_eq h2]
  exact ae_map_iff mk_meas.aemeasurable ((show Measurable fun p : Mk => ((w.1, p), w.2) by fun_prop) hG)

theorem nul_cube {ν : Measure ℂ} [SFinite ν] {N : Set Tri} (hN : MeasurableSet N) :
    Nul ν ν N ↔ ∀ᵐ q ∂ν.prod (ν.prod ν), q ∉ N := by
  have m : ∀ p₀ : ℂ, MeasurableSet {r : ℂ × ℂ | ((p₀, r) : Tri) ∉ N} := fun p₀ => measurable_prodMk_left hN.compl
  refine Iff.trans ?_ (Measure.ae_prod_iff_ae_ae (p := fun q : Tri => q ∉ N) hN.compl).symm
  refine eventually_congr (ae_of_all _ fun p₀ => ?_)
  refine Iff.trans ?_ (Measure.ae_prod_iff_ae_ae (p := fun r : ℂ × ℂ => ((p₀, r) : Tri) ∉ N) (m p₀)).symm
  exact (Measure.ae_ae_comm (p := fun u p₂ => ((p₀, u, p₂) : Tri) ∉ N) (m p₀)).symm

variable {Ω : Window} {F : Set (Fld Ω)} {a : ℂ}

theorem read_meas (Ω : Window) : Measurable fun z : (State × Mk) × ℝ => restrictField Ω (fld (resampledState z.1.1 z.1.2, z.2)) :=
  (Lib.N2_3R.measurable_restrictField le_top).comp
    (fld_meas.comp ((P46.measurable_resampledState.comp measurable_fst).prodMk measurable_snd))

theorem read_sc_meas (ha : a ≠ 0) (Ω : Window) :
    Measurable fun z : (State × Mk) × ℝ => restrictField Ω (sc a (fld (resampledState z.1.1 z.1.2, z.2))) :=
  (Lib.N2_3R.measurable_restrictField le_top).comp ((sc_meas ha).comp
    (fld_meas.comp ((P46.measurable_resampledState.comp measurable_fst).prodMk measurable_snd)))

/-- Null sets for the sphere are null for the resampled sphere. -/
theorem resampled_null (hF : MeasurableSet F) (h : ∀ᵐ w ∂stateLaw, restrictField Ω (fld w) ∉ F) :
    ∀ᵐ w ∂stateLaw, ∀ᵐ q ∂cube w.1, restrictField Ω (fld (resampledState w.1 (mk q), w.2)) ∉ F := by
  have m1 : Measurable fun z : State × Mk => resampledState z.1 z.2 := P46.measurable_resampledState
  have e : (QQ.prod (gaussianReal 0 1)).map (Prod.map (fun z : State × Mk => resampledState z.1 z.2) id) = stateLaw := by
    rw [← Measure.map_prod_map _ _ m1 measurable_id, Measure.map_id]
    congr 1
    exact P513.resampling.stationary
  rw [← e] at h
  have h1 := ae_of_ae_map (m1.prodMap measurable_id).aemeasurable h
  exact (three_iff (read_meas Ω hF.compl)).1 ((order (read_meas Ω hF.compl)).1 h1)

/-- The scaling near one good triple. -/
theorem scale_near (ha : a ≠ 0) {ρ : ℝ} (hρ : 0 < ρ) (hΩ : ∀ w ∈ points Ω, ρ ≤ dist w 0 ∧ ρ ≤ dist w 1 ∧ ρ ≤ dist w a⁻¹)
    {r : ℝ} (hr : r ≤ ‖a‖) (hr' : r ≤ ρ * ‖a‖) (hF : MeasurableSet F) (h : ∀ᵐ w ∂stateLaw, restrictField Ω (fld w) ∉ F)
    {p : Tri} (hg : Good r p) :
    ∃ N ∈ 𝓝 p, ∀ᵐ w ∂stateLaw, ∀ᵐ q ∂cube w.1, q ∈ N → restrictField Ω (sc a (fld (resampledState w.1 (mk q), w.2))) ∉ F := by
  obtain ⟨δ, hδ, V, W, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10⟩ := windows ha hρ hΩ hr hr' hg
  have hd := hg.den hr
  let B : Set Tri := Metric.ball (mv a p) δ
  let M : Set (Fld V × Tri) := {z | z.2 ∈ B ∧ chg 2 Ω (gch z.2) z.1 ∈ F}
  have hM : MeasurableSet M := chart_meas measurableSet_ball
    (fun q hq => gch_conf (w10 q hq).1 (w10 q hq).2.1 (w10 q hq).2.2) hF
  have inB : ∀ q : Tri, q ∈ B ↔ dist q.1 p.1 < δ ∧ dist q.2.1 (gch p a) < δ ∧ dist q.2.2 p.2.2 < δ := fun q => by
    change dist q (mv a p) < δ ↔ _
    rw [Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff]; rfl
  have hbox : ∀ k q, (k, q) ∈ M → q.1 ∈ points V ∧ q.2.1 ∈ Metric.ball (gch p a) δ ∧ q.2.2 ∈ points V := fun k q hq =>
    have := (inB q).1 hq.1
    ⟨w8 this.1, this.2.1, w9 this.2.2⟩
  have hW : closure (points W) ⊆ points S01.sampledPlaneWindow := by rw [P54.sampledWindow_points]; exact w2
  have h1 : ∀ᵐ w ∂stateLaw, Nul (ar w.1) (ar w.1) (sl M (restrictField V (fld w))) := by
    filter_upwards [resampled_null hF h, ar_prob'] with w hw hp
    rw [nul_cube (sl_meas hM _)]
    filter_upwards [hw] with q hq hqM
    refine hq ?_
    have := w10 q hqM.1
    rw [res_field this.1 this.2.1 this.2.2]
    exact hqM.2
  have h2 := step w1 hW w3 hδ w4 w5 w6 w7 ha hM hbox h1
  let N : Set Tri := {q | q.2.1 ∈ Metric.ball p.2.1 δ ∧ Dis q ∧ den q a ≠ 0 ∧ mv a q ∈ B}
  have cg : ContinuousAt (fun q : Tri => gch q a) p := by
    simp only [gch_eq]
    unfold den at hd ⊢
    exact ContinuousAt.div (by fun_prop) (by fun_prop) hd
  have hN : N ∈ 𝓝 p := by
    have o1 : IsOpen {q : Tri | q.2.1 ≠ q.1} := isOpen_ne_fun (by fun_prop) (by fun_prop)
    have o2 : IsOpen {q : Tri | q.2.1 ≠ q.2.2} := isOpen_ne_fun (by fun_prop) (by fun_prop)
    have o3 : IsOpen {q : Tri | q.1 ≠ q.2.2} := isOpen_ne_fun (by fun_prop) (by fun_prop)
    have o4 : IsOpen {q : Tri | den q a ≠ 0} := isOpen_ne_fun (by unfold den; fun_prop) (by fun_prop)
    have o5 : IsOpen {q : Tri | q.2.1 ∈ Metric.ball p.2.1 δ} :=
      Metric.isOpen_ball.preimage (by fun_prop : Continuous fun q : Tri => q.2.1)
    have o6 : ∀ᶠ q in 𝓝 p, mv a q ∈ B :=
      (continuousAt_fst.prodMk (cg.prodMk (by fun_prop : ContinuousAt (fun q : Tri => q.2.2) p))).eventually_mem
        (Metric.ball_mem_nhds _ hδ)
    filter_upwards [o1.mem_nhds hg.dis.1, o2.mem_nhds hg.dis.2.1, o3.mem_nhds hg.dis.2.2, o4.mem_nhds hd,
      o5.mem_nhds (Metric.mem_ball_self hδ), o6] with q b1 b2 b3 b4 b5 b6 using ⟨b5, ⟨b1, b2, b3⟩, b4, b6⟩
  refine ⟨N, hN, ?_⟩
  filter_upwards [h2, ar_prob'] with w hw hp
  have hm : MeasurableSet {q : Tri | q.2.1 ∈ Metric.ball p.2.1 δ ∧ q.1 ≠ q.2.2 ∧ den q a ≠ 0 ∧
      (restrictField V (fld w), ((q.1, gch q a, q.2.2) : Tri)) ∈ M} := by
    have c1 : Measurable fun z : Tri => z.2.1 := by fun_prop
    have c2 : Measurable fun z : Tri => den z a := by unfold den; fun_prop
    have c3 : Measurable fun z : Tri => (restrictField V (fld w), ((z.1, gch z a, z.2.2) : Tri)) := by
      unfold gch P10.mobiusLocal; fun_prop
    refine (c1 measurableSet_ball).inter (MeasurableSet.inter ?_ ((c2 (measurableSet_singleton 0).compl).inter (c3 hM)))
    exact (measurableSet_eq_fun (by fun_prop) (by fun_prop)).compl
  rw [nul_cube hm] at hw
  filter_upwards [hw] with q hq hqN hqF
  refine hq ⟨hqN.1, hqN.2.1.2.2, hqN.2.2.1, hqN.2.2.2, ?_⟩
  have := w10 _ hqN.2.2.2
  rw [res_scaled ha hqN.2.1 hqN.2.2.1 this.2.1 this.2.2] at hqF
  exact hqF

/-- **Scalings keep null sets away from the marks.** -/
theorem scale_null (ha : a ≠ 0) {ρ : ℝ} (hρ : 0 < ρ) (hΩ : ∀ w ∈ points Ω, ρ ≤ dist w 0 ∧ ρ ≤ dist w 1 ∧ ρ ≤ dist w a⁻¹)
    (hF : MeasurableSet F) (h : ∀ᵐ w ∂stateLaw, restrictField Ω (fld w) ∉ F) :
    ∀ᵐ w ∂stateLaw, restrictField Ω (sc a (fld w)) ∉ F := by
  have ha' : 0 < ‖a‖ := norm_pos_iff.2 ha
  set r : ℝ := min ‖a‖ (ρ * ‖a‖) with hr
  have hr0 : 0 < r := lt_min ha' (mul_pos hρ ha')
  choose! N hN hNe using fun p (hp : p ∈ {p | Good r p}) => scale_near ha hρ hΩ (min_le_left _ _) (min_le_right _ _) hF h hp
  obtain ⟨t, hts, htc, htU⟩ := TopologicalSpace.countable_cover_nhdsWithin fun p hp => mem_nhdsWithin_of_mem_nhds (hN p hp)
  have h1 : ∀ᵐ w ∂stateLaw, ∀ᵐ q ∂cube w.1, Good r q → restrictField Ω (sc a (fld (resampledState w.1 (mk q), w.2))) ∉ F := by
    filter_upwards [(ae_ball_iff htc).2 fun p hp => hNe p (hts hp)] with w hw
    filter_upwards [(ae_ball_iff htc).2 hw] with q hq hg
    obtain ⟨p, hp, hqp⟩ := mem_iUnion₂.1 (htU hg)
    exact hq p hp hqp
  let B : Set Sphere := pt '' Metric.ball 0 r
  have oB : IsOpen B := OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
  have mB : MeasurableSet B := oB.measurableSet
  have mm : MeasurableSet {p : Mk | ∀ i, p i ∈ B} := by
    rw [ofPred_forall]; exact MeasurableSet.iInter fun i => (measurable_pi_apply i) mB
  let G : Set ((State × Mk) × ℝ) := {z | Function.Injective (S02.trackedPoint z.1.2) → (∀ i, (exch z.1).2 i ∈ B) →
    restrictField Ω (sc a (fld (resampledState z.1.1 z.1.2, z.2))) ∉ F}
  have hG : MeasurableSet G := by
    refine MeasurableSet.imp (measurable_fst.snd (P46.measurableSet_tracked_injective 3)) (MeasurableSet.imp ?_ (read_sc_meas ha Ω hF.compl))
    exact (exch_meas.snd.comp measurable_fst) mm
  have h2 : ∀ᵐ z ∂QQ.prod (gaussianReal 0 1), z ∈ G := by
    refine (order hG).2 ((three_iff hG).2 ?_)
    filter_upwards [h1] with w hw
    filter_upwards [hw] with q hq i1 i2
    exact hq (symm_marks i1 i2)
  let G' : Set ((State × Mk) × ℝ) := {z | (∀ i, z.1.2 i ∈ B) → restrictField Ω (sc a (fld (z.1.1, z.2))) ∉ F}
  have mr : Measurable fun w : State × ℝ => restrictField Ω (sc a (fld w)) :=
    (Lib.N2_3R.measurable_restrictField le_top).comp ((sc_meas ha).comp fld_meas)
  have hG' : MeasurableSet G' :=
    MeasurableSet.imp (measurable_fst.snd mm) ((mr.comp (measurable_fst.fst.prodMk measurable_snd)) hF.compl)
  have h3 : ∀ᵐ z ∂QQ.prod (gaussianReal 0 1), z ∈ G' := by
    have e : (QQ.prod (gaussianReal 0 1)).map (Prod.map exch id) = QQ.prod (gaussianReal 0 1) := by
      rw [← Measure.map_prod_map _ _ exch_meas measurable_id, Measure.map_id, exch_law]
    rw [← e]
    refine (ae_map_iff (exch_meas.prodMap measurable_id).aemeasurable hG').2 ?_
    filter_upwards [h2, (Measure.quasiMeasurePreserving_fst (μ := QQ) (ν := gaussianReal 0 1)).ae tracked] with z hz hi
    exact hz hi
  have h4 := (order hG').1 h3
  have fs := (Measure.quasiMeasurePreserving_fst (μ := (Pcrit : Measure State)) (ν := gaussianReal 0 1)).ae
    (P784.full_support P1437.sphere_area_input)
  filter_upwards [h4, fs] with w hw hs hbad
  have hB := hs B oB ⟨pt 0, 0, Metric.mem_ball_self hr0, rfl⟩
  have h5 : threeAreaMarks (w.1.2 : Measure Sphere) {p : Mk | ∀ i, p i ∈ B} = 0 := by
    refine measure_mono_null (fun p hp => ?_) (ae_iff.1 hw)
    exact fun hc => hc hp hbad
  rw [P49.threeAreaMarks_eq_pi, show {p : Mk | ∀ i, p i ∈ B} = Set.pi univ fun _ => B by ext p; simp, S01.iidSamples, Measure.pi_pi,
    Finset.prod_const] at h5
  exact hB.ne' (pow_eq_zero_iff (by simp) |>.1 h5)

end CriticalFK.P1627
#print axioms CriticalFK.P1627.scale_null
