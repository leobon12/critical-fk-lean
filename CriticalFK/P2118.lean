import CriticalFK.K23Given
import CriticalFK.P1191Plan
import CriticalFK.P1567Main

/-! P2118: `P1191.Gap1`. Along keys whose scales converge to a rich limit all charts are good from some size on, and there the private
tapes have exactly their product law given key, header and fillings of the entries. So the difference is exactly zero from some size on. -/
noncomputable section
open Set MeasureTheory Filter Topology ProbabilityTheory
open scoped Classical ENNReal
namespace CriticalFK.P2118
open I01 P1404 P562 P564 P1191

-- another file, imported indirectly, has a second instance on `Option ℕ`; the statement of `P1191` uses the first one
attribute [-instance] CriticalFK.P165.instMeasurableSpaceOptionNat_criticalFK

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {c : FiniteChartCode} {bound : ℕ} {I : Finset ℕ}

/-- **Near a rich limit every sweep cuts off a disk of positive perimeter.** -/
theorem live_along (hP : Tendsto p.scale atTop atTop) {s : ChartScales} (hs : P1567.Rich c s) {σ : ℕ → ChartScales}
    (hσ : Tendsto σ atTop (𝓝 s)) : ∀ᶠ j in atTop, ∀ z : Ω × MosaicMarks, finiteScales c (p.finite j z.1) (p.scale j) z.2 = σ j →
      P1302.LiveSweeps (finiteMosaicPieces (p.finite j z.1) (p.scale j) c.key.requests z.2) := by
  have one : ∀ i ∈ Finset.range (mosaicRequests c.key.requests).length, ∀ᶠ j in atTop, ∀ z : Ω × MosaicMarks,
      finiteScales c (p.finite j z.1) (p.scale j) z.2 = σ j → ∀ r, (mosaicRequests c.key.requests)[i]? = some r → r.isSweep = true →
        ∃ e ∈ (readMosaicPiece (p.finite j z.1) (p.scale j) (mosaicRequests c.key.requests) z.2 i r).events, 0 < e.child.filling.1 := by
    intro i _
    cases hr : (mosaicRequests c.key.requests)[i]? with
    | none => exact .of_forall fun j z _ r h => by cases h
    | some r0 =>
      cases r0 with
      | sweep n t u =>
        obtain ⟨s₀, hs₀⟩ := P1567.sweep_number hr
        rcases hs s₀ with hno | hdeep
        · refine .of_forall fun j z _ => ?_
          have := (hno (p.finite j z.1) (p.scale j) z.2).symm.trans (hs₀ (p.finite j z.1) (p.scale j) z.2)
          cases this
        obtain ⟨η, hη, M, hdeep⟩ := hdeep 1
        have hx : Tendsto (fun j => (σ j).2.2 s₀) atTop (𝓝 (s.2.2 s₀)) :=
          ((continuous_apply s₀).comp (continuous_snd.comp continuous_snd)).continuousAt.tendsto.comp hσ
        filter_upwards [hdeep.near hx hη, hP.eventually_gt_atTop 1, hP.eventually_ge_atTop (6 / η)] with j hj hP1 hP2 z hz r hr' _
        cases hr'
        rw [← hz] at hj
        obtain ⟨J, hJ, hJ'⟩ := hj.moves hP1 (half_pos hη)
        obtain ⟨k, hk⟩ := Finset.card_pos.1 (Nat.lt_of_succ_le hJ)
        obtain ⟨y, h3, h4⟩ := hJ' k hk
        have hbig : 3 ≤ η / 2 * p.scale j := by
          have := (div_le_iff₀ hη).1 hP2; linarith
        have h5 : y.2 ≤ -3 := by
          have : (y.2 : ℝ) ≤ ((-3 : ℤ) : ℝ) := by push_cast; linarith
          exact_mod_cast this
        simp only [actualSweep, hs₀, Option.map_some, Option.getD_some, List.getElem?_map] at h3
        obtain ⟨y1, h6, rfl⟩ := Option.map_eq_some_iff.1 h3
        obtain ⟨e, h7, rfl⟩ := Option.map_eq_some_iff.1 h6
        exact ⟨e, List.mem_of_getElem? h7, P1567.step_pos (P1118.sweep_event rfl h7) h5⟩
      | _ => exact .of_forall fun j z _ r h h' => by cases h; cases h'
  filter_upwards [(eventually_all_finset _).2 one] with j hj z hz q hq hsw
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hq
  obtain ⟨h1, h2⟩ := request_at hi
  rw [h2]
  exact hj i (Finset.mem_range.2 (List.getElem?_eq_some_iff.1 h1).1) z hz _ h1 hsw

/-- **From some size on the conditional law lives on the good charts.** -/
theorem good_along (hc : c.Separable) (hP : Tendsto p.scale atTop atTop) (hf : ∀ j, Measurable (p.finite j))
    (hl : ∀ j, p.law.map (p.finite j) = pairLaw (p.scale j)) {s : ChartScales} (hs : P1567.Rich c s) {a : ℕ → RawChartKey c}
    (ha : Tendsto (fun j => keyScales c (p.scale j) (a j)) atTop (𝓝 s)) : ∀ᶠ j in atTop, ∀ᵐ z ∂givenKey p c bound j (a j), z ∈ goodSet p c j := by
  have : IsProbabilityMeasure seedLaw := P1302.seedLaw_prob
  have : IsProbabilityMeasure seedsLaw := P1302.seedsLaw_prob
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  filter_upwards [live_along hP hs ha] with j hj
  have hbit : ∀ᵐ ω ∂p.law, (p.finite j ω).2.2.2 = false := by
    have h := P1311.start_bit (p.scale j)
    rw [← hl] at h
    exact ae_of_ae_map (hf j).aemeasurable h
  have h1 : ∀ᵐ z ∂finiteChartMeasure p c bound j, (p.finite j z.1).2.2.2 = false :=
    ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae hbit)
  have h2 : ∀ᵐ z ∂finiteChartMeasure p c bound j, z ∈ finiteChartEvent p c bound j :=
    ae_restrict_mem (P1115.event_measurable p c bound j (hf j))
  have hac : givenKey p c bound j (a j) ≪ finiteChartMeasure p c bound j := cond_absolutelyContinuous
  have h3 : ∀ᵐ z ∂givenKey p c bound j (a j), finiteKey p c j z = a j :=
    ae_cond_mem (finiteKey_measurable (hf j) ((Set.to_countable {a j}).measurableSet))
  filter_upwards [hac.ae_le h1, hac.ae_le h2, h3] with z z1 z2 z3
  exact ⟨z2.2, hj z (by rw [← P1192.key_scales hc z2, z3]), z1⟩

/-- **Exact resampling**: the two integrals agree. The private tapes are those which show the head of the central ring; their law given key, header and fillings of the
entries is `K23.heard_law`. -/
theorem integrals_eq {j : ℕ} [IsProbabilityMeasure p.law] (hcb : ChartCutBorel) (hc : c.Separable) (hP : 0 < p.scale j) (hf : Measurable (p.finite j))
    (hl : p.law.map (p.finite j) = pairLaw (p.scale j)) {k : RawChartKey c} (hG : ∀ᵐ z ∂givenKey p c bound j k, z ∈ goodSet p c j)
    {Φ : (Fin c.blocks → BlockSeeds) × Header × (I → S08.Filling × Seeds) → ℝ} (hΦ : Measurable Φ) {B : ℝ} (hB : ∀ e, |Φ e| ≤ B) :
    ∫ z, Φ (blockTapes p c j z, headerAt p c j z, fun i => tapeOfEntry p c j z i) ∂givenKey p c bound j k =
      ∫ z, tapeMean c I Φ (headerAt p c j z, fun i => (tapeOfEntry p c j z i).1) ∂givenKey p c bound j k :=
  K23.integrals_shown hcb hc hP hf hl hG hΦ hB

/-- **`P1191.Gap1`: the private uniforms are fresh, given the key, the header and the fillings of the entries.** -/
theorem Gap1_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P1191.Gap1 := by
  unfold P1191.Gap1
  rw [rules_same]
  intro Ω _ p F L h c hc bound
  have hc : c.Separable := hc
  have h : IsBlockExtraction p F L := h
  have B : P1192.BorelReads := ⟨CriticalFK.P551.BlockReadoutBorel_of, CriticalFK.P551.ChartCutBorel_of,
    CriticalFK.P551.ChartMarkingFinite_of⟩
  have hj := h.1.1.2.1
  have : IsProbabilityMeasure p.law := h.1.1.2.2.1.1
  refine ⟨{s | P1567.Rich c s}, P1567.rich_ae h1 h3 h hc B bound, fun s hs a ha I Φ C hΦ hC => ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [good_along (bound := bound) hc h.1.1.1 (fun j => (hj j).2.1) (fun j => (hj j).2.2) hs ha.2] with j hG
  exact (sub_eq_zero.2 (integrals_eq B.cut hc (hj j).1 (hj j).2.1 (hj j).2.2 hG (hΦ j) (hC j))).symm

end CriticalFK.P2118
#print axioms CriticalFK.P2118.Gap1_of
