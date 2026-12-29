import CriticalFK.P1404Law
import CriticalFK.P1311Estimate
import CriticalFK.P1404Stable
import CriticalFK.P1513Follow
import CriticalFK.P964Law
import CriticalFK.P1291Law

/-! P1404: at almost every sample and for almost all marks every sweep of a realized chart cuts off a disk of positive perimeter, from
some size on. So the charts with a dead sweep have vanishing mass. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1404
open I01 S08 P1153 P1374 P1160

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks}

/-- A window which is not empty infinitely often contains the step of a jump of the limit, from some size on. -/
theorem jump_inside (g : Base p ω) (hD : P1291.Dense p ω) {a : S12.Address} {v} (hv : (p.limit ω).tree a = .inr v) {f k : ℕ → ℕ} {s τ : ℝ≥0}
    (hs : End p ω a v f s) (ht : End p ω a v k τ) (hτ : (τ : ℝ) ≤ (life v).toReal) (h : ∃ᶠ j in atTop, f j < k j) :
    ∃ I : ℕ → ℕ, ∀ᶠ j in atTop, f j ≤ I j ∧ I j < k j ∧ ∃ e, (requestTrace (p.finite j ω) a)[I j]? = some e ∧ 0 < e.child.filling.1 := by
  have top_le : ∀ {σ : ℝ≥0}, (σ : ℝ) ≤ (life v).toReal → σ ≤ top v := fun {σ} h => by
    rw [top, ← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity)]; linarith
  have key : ∀ θ : ℝ≥0, G (path v) θ ≠ 0 → (θ : ℝ) ≤ (life v).toReal →
      (∀ I, At p ω a v I θ → ∀ᶠ j in atTop, f j ≤ I j ∧ I j < k j) →
      ∃ I : ℕ → ℕ, ∀ᶠ j in atTop, f j ≤ I j ∧ I j < k j ∧ ∃ e, (requestTrace (p.finite j ω) a)[I j]? = some e ∧ 0 < e.child.filling.1 := by
    intro θ h0 h1 h2
    obtain ⟨I, n, hI, hk⟩ := jump_kid g hv (top_le h1) h0
    refine ⟨I, ?_⟩
    filter_upwards [h2 I hI, hk, kid_pos g hv hI h0] with j ⟨q1, q2⟩ ⟨e, c, q3, _⟩ q4
    exact ⟨q1, q2, e, q3, q4 e q3⟩
  rcases lt_trichotomy s τ with h1 | rfl | h1
  · obtain ⟨σ, ⟨h2, h3⟩, h4⟩ := hD a v hv s τ h1 hτ
    refine key σ h4 ((NNReal.coe_le_coe.2 h3.le).trans hτ) fun I hI => ?_
    filter_upwards [lt_ev g tendsto_id (hs.tendsto g hv) (at_tendsto g hv hI) (NNReal.coe_lt_coe.2 h2),
      lt_ev g tendsto_id (at_tendsto g hv hI) (ht.tendsto g hv) (NNReal.coe_lt_coe.2 h3)] with j q1 q2
    exact ⟨q1.le, q2⟩
  · rcases hs with ⟨h0, h2⟩ | ⟨h0, I, c, -, h2, h3⟩
    · obtain ⟨-, h4⟩ := ht.resolve_right fun h => h.1 h0
      obtain ⟨j, hj⟩ := h.exists
      rw [h2, h4] at hj
      exact absurd hj (lt_irrefl _)
    · obtain ⟨-, I', c', hc', h4, h5⟩ := ht.resolve_left fun h => h0 h.1
      refine key s h0 hτ fun J hJ => ?_
      have h6 := h2.same g hv h4
      have h7 := h2.same g hv hJ
      obtain ⟨j, hj, q1, q2, q3⟩ := (h.and_eventually (h3.and (h5.and h6))).exists
      filter_upwards [h3, h5, h6, h7] with j r1 r2 r3 r4
      omega
  · obtain ⟨j, hj, h2⟩ := (h.and_eventually
      (lt_ev g tendsto_id (ht.tendsto g hv) (hs.tendsto g hv) (NNReal.coe_lt_coe.2 h1))).exists
    exact absurd hj (lt_asymm h2)

/-- **One sweep**: if it is valid infinitely often, it is alive from some size on whenever it is valid. -/
theorem sweep_alive (g : Base p ω) (hD : P1291.Dense p ω) (hQ : Quiet (p.limit ω) m) {h i : ℕ} {n : S12.Address} {t u : MosaicTime}
    (hq : Positive (mosaicRequests h)) :
    ∀ᶠ j in atTop, (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i (.sweep n t u)).Valid (p.scale j) (mosaicRequests h) m →
      ∃ e ∈ (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i (.sweep n t u)).events, 0 < e.child.filling.1 := by
  by_contra hcon
  have hV : ∃ᶠ j in atTop, (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i (.sweep n t u)).Valid (p.scale j) (mosaicRequests h) m ∧
      ¬ ∃ e ∈ (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i (.sweep n t u)).events, 0 < e.child.filling.1 :=
    (not_eventually.1 hcon).mono fun j hj => Classical.not_imp.1 hj
  obtain ⟨a, v, ha, hf⟩ := follow g n (P1513.persist g n (hV.mono fun j hj => P1311.state_caller hj.1.2.1))
  have ht : ∀ᶠ j in atTop, ValidTime (p.finite j ω) (p.scale j) (mosaicRequests h) m n t :=
    P1513.time_persist g ha hf hq (hV.mono fun j hj => hj.1.2.2.2.1)
  have hu : ∀ᶠ j in atTop, ValidTime (p.finite j ω) (p.scale j) (mosaicRequests h) m n u :=
    P1513.time_persist g ha hf hq (hV.mono fun j hj => hj.1.2.2.2.2.1)
  have good : ∀ {w : MosaicTime}, (∀ᶠ j in atTop, ValidTime (p.finite j ω) (p.scale j) (mosaicRequests h) m n w) →
      ∀ lo hi k, w = .mark lo hi k → G (path v) (mosaicTime m w).toNNReal = 0 := by
    rintro w hw lo hi k rfl
    obtain ⟨j, hj⟩ := hw.exists
    exact (hQ lo hi k (by exact_mod_cast hj.1.2.1) a v ha).1
  obtain ⟨f, s, hf1, hf2⟩ := end_of g ha hf hq ht (good ht)
  obtain ⟨k, τ, hk1, hk2⟩ := end_of g ha hf hq hu (good hu)
  have hlife : (τ : ℝ) ≤ (life v).toReal := by
    refine le_of_tendsto_of_tendsto_of_frequently (hk1.tendsto g ha) (node_parts g.scale ha (g.node a) (g.life a v ha)).2.1 ?_
    refine (hV.and_eventually (hk2.and (hf.and ((T_atTop g.scale).eventually_gt_atTop 0)))).mono ?_
    rintro j ⟨h2, h1, h3, h4⟩
    have h5 := state_length (x := p.finite j ω) (n := n) (l := requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n u) h2.1.2.2.1
    rw [h1, P1374.trace_same h3] at h5
    exact (div_le_div_iff_of_pos_right h4).2 (by exact_mod_cast h5)
  have hlt : ∃ᶠ j in atTop, f j < k j := by
    refine (hV.and_eventually (hf2.and hk2)).mono ?_
    rintro j ⟨h2, h3, h4⟩
    rw [← h3, ← h4]
    exact h2.1.2.2.2.2.2.1
  obtain ⟨I, hI⟩ := jump_inside g hD ha hf1 hk1 hlife hlt
  obtain ⟨j, ⟨-, h1⟩, h2, h3, h4, q1, q2, e, he, hpos⟩ := (hV.and_eventually (hf2.and (hk2.and (hf.and hI)))).exists
  refine h1 ⟨e, ?_, hpos⟩
  change e ∈ ((mosaicTrace (p.finite j ω) n).drop (requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n t)).take
    (requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n u - requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n t)
  rw [h2, h3, P1374.trace_same h4]
  refine List.mem_of_getElem? (i := I j - f j) ?_
  rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.add_sub_cancel' q1]
  exact he

theorem positive_of {x : PalmSample} {P : ℝ} {h : ℕ} (hv : ∀ q ∈ finiteMosaicPieces x P h m, q.Valid P (mosaicRequests h) m) :
    Positive (mosaicRequests h) := by
  have key : ∀ r ∈ mosaicRequests h, ∃ i, (readMosaicPiece x P (mosaicRequests h) m i r).Valid P (mosaicRequests h) m := by
    intro r hr
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hr
    refine ⟨i, hv _ (List.mem_of_getElem? (i := i) ?_)⟩
    rw [P865.pieces_get, P865.pieceAt, hi]; rfl
  intro r hr b ε hk
  obtain ⟨i, -, -, -, hj⟩ := key r hr
  rw [P562.readMosaicPiece_request] at hj
  rcases hk with rfl | rfl | ⟨t, u, rfl⟩
  · exact hj.1
  · exact hj.1
  · exact hj.1

/-- All sweeps of a chart. -/
theorem live_ev (g : Base p ω) (hD : P1291.Dense p ω) (hQ : Quiet (p.limit ω) m) (c : FiniteChartCode) :
    ∀ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m →
      P1302.LiveSweeps (finiteMosaicPieces (p.finite j ω) (p.scale j) c.key.requests m) := by
  by_cases hq : Positive (mosaicRequests c.key.requests)
  swap
  · exact .of_forall fun j hj => absurd (positive_of hj.1.2.1) hq
  have hall : ∀ᶠ j in atTop, ∀ i : Fin (mosaicRequests c.key.requests).length, ∀ n t u, (mosaicRequests c.key.requests)[i] = .sweep n t u →
      (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests c.key.requests) m i (.sweep n t u)).Valid (p.scale j) (mosaicRequests c.key.requests) m →
      ∃ e ∈ (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests c.key.requests) m i (.sweep n t u)).events, 0 < e.child.filling.1 := by
    refine eventually_all.2 fun i => ?_
    cases hr : (mosaicRequests c.key.requests)[i] with
    | sweep n t u =>
      filter_upwards [sweep_alive g hD hQ (i := i) (n := n) (t := t) (u := u) hq] with j hj n' t' u' he
      cases he
      exact hj
    | _ => exact .of_forall fun j n t u he => by cases he
  filter_upwards [hall] with j hj hre q hq' hs
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hq'
  have hi' := hi
  rw [P865.pieces_get, P865.pieceAt] at hi'
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 hi'
  rw [P865.request_eq] at hs
  have hv := hre.1.2.1 _ hq'
  obtain ⟨hlt, hr'⟩ := List.getElem?_eq_some_iff.1 hr
  cases r with
  | sweep n t u => exact hj ⟨i, hlt⟩ n t u hr' hv
  | _ => cases hs

/-- **Dead sweeps are rare.** -/
theorem deadRare (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : DeadRare := by
  intro Ω _ p F L hex c hc bound
  have hpm : IsMarkedPrimaryExtraction p := hex.1
  have X := P964.ext_raw h1 h3 hpm
  have pp := X.prob
  have : IsProbabilityMeasure seedLaw := P1302.seedLaw_prob
  have : IsProbabilityMeasure seedsLaw := P1302.seedsLaw_prob
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  have hB : MeasurableSet {z : Ω × MosaicMarks | boundedChartMarks c bound z.2} :=
    measurableSet_setOfPred.2 ((P1115.bounded_measurable c bound).comp measurable_snd)
  set μ := (p.law.prod mosaicMarkLaw).restrict {z | boundedChartMarks c bound z.2} with hμ
  have hfinite : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    rw [hμ, Measure.restrict_apply_univ]
    have : {z : Ω × MosaicMarks | boundedChartMarks c bound z.2} = univ ×ˢ {m | boundedChartMarks c bound m} := by ext; simp
    rw [this, Measure.prod_prod, measure_univ, one_mul]
    exact P1302.boundedMarks_finite c bound
  have hφ : ∀ j, Measurable (Prod.map (p.finite j) id : Ω × MosaicMarks → PalmSample × MosaicMarks) :=
    fun j => (X.finite j).prodMap measurable_id
  set S : ℕ → Set (Ω × MosaicMarks) := fun j => {z | c.Realized (p.finite j z.1) (p.scale j) z.2 ∧
    ¬ P1302.LiveSweeps (finiteMosaicPieces (p.finite j z.1) (p.scale j) c.key.requests z.2)} with hS
  have hSm : ∀ j, MeasurableSet (S j) := fun j => measurableSet_setOfPred.2
    (((P1115.realized_measurable c (p.scale j)).comp (hφ j)).and ((P1302.live_measurable c (p.scale j)).comp (hφ j)).not)
  have hae : ∀ᵐ z ∂μ, ∃ _ : ℕ, ∀ᶠ j in atTop, z ∉ S j := by
    refine ae_restrict_of_ae ?_
    filter_upwards [quiet_ae X.tree (X.conv.mono fun ω h => h.good), Measure.quasiMeasurePreserving_fst.ae (P964.base_ae X),
      Measure.quasiMeasurePreserving_fst.ae (P1291.limit_nodes h1 h3 hpm)] with z z1 z2 z3
    exact ⟨0, (live_ev z2 z3.2 z1 c).mono fun j hj h => h.2 (hj h.1)⟩
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨-, hK⟩ := P1302.uniform_of_ae μ (fun _ => S) (fun _ => hSm) (fun _ _ => subset_rfl) hae hε
  filter_upwards [hK] with j hj
  refine le_trans ?_ hj
  have hE : MeasurableSet (finiteChartEvent p c bound j) := P1115.event_measurable p c bound j (X.finite j)
  rw [finiteChartMeasure, hμ, Measure.restrict_apply' hE, Measure.restrict_apply' hB]
  exact measure_mono fun z hz => ⟨⟨hz.2.2, hz.1⟩, hz.2.1⟩

end CriticalFK.P1404
#print axioms CriticalFK.P1404.deadRare
