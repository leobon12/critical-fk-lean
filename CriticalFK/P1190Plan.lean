import CriticalFK.P1190Checks

/-! P1190: exact transport reduced to finite localization and exceptional geometry.
The gaps concern disjoint proofs; no one of them assumes another gap. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1190
open I01 P564

/-- FRESH LOCALIZATION. Use P659.SideData.across/marked
and fresh_related, then P659.descend_related and the callerNode coordinates.
P1118Keys supplies occurrence permutations and loop translation; prove the
translatedBirth/birthMap converse on actual birth keys. The cap coin is patched
by entryTape; it is outside the interior (P1118.exact_whole). Include point
descendants: their fresh source is zero, but their direction still needs proof. -/
def Gap1 : Prop :=
  ∀ (k : ℕ) (x : FiniteSample k) (d : FanCaller (ST1.representative x.1.1))
    (P : ℝ) (m : EntryMode), EntryGeometry x d → d.fresh = true →
    0 < d.disk.filling.1 → ModeFits x d m →
    callerTree x d P (pairAreaUnit P) = entryTree P d.disk.filling (localTape x d) m

/-- INHERITED LOCALIZATION. P564LabelChecks recovers each
integer boundary position, with p as the common outside sentinel. Generalize
P659.CallerRel to permit this collapse of outside targets, keeping their Option
status and boundary indices. P1190.eligible_from_targets recovers the eligible set; InheritedClear
ensures discarded outside targets cannot reenter a descendant. Induct through
P659.events_related, detachedCaller, terminalCaller and the stable child sort. -/
def Gap2 : Prop :=
  ∀ (k : ℕ) (x : FiniteSample k) (d : FanCaller (ST1.representative x.1.1))
    (P : ℝ) (m : EntryMode), EntryGeometry x d → d.fresh = false →
    0 < d.disk.filling.1 → Visits x.2 → InheritedClear d → ModeFits x d m →
    callerTree x d P (pairAreaUnit P) = entryTree P d.disk.filling (localTape x d) m

/-- FINITE ENTRY INVARIANTS. Induct over mosaicCaller,
terminalEntry and sweepEntry. Use P659.cut_located/event_located and
P1118Pieces for injectivity and rerooting; fresh entries have their actual birth
signs, while inherited entries start at zero and are negative. Prove Visits
by independent positive-probability slot cells (P958.cell_mass), countable
intersection over keys and slots, and the finite pairLaw marginal. No limit is used. -/
def Gap3 : Prop :=
  OnBlockCharts fun p _ _ c => ∀ bound j i,
    ∀ᵐ z ∂finiteChartMeasure p c bound j, EntryFacts p c j z i

/-- CONDITIONAL EXCEPTIONS. Exclude perimeter-zero entries
and inherited rims with a target already removed or hidden in the interior.
Use the finite piece boundary identities, S08 route estimates and S09.P5_17,
and the preterminal chart restrictions in HasMosaicLimits. Distinct positive
limit jumps stabilize a fixed sweep rank. The bound must hold given EVERY
convergent sequence of valid raw keys; unconditional convergence is insufficient. -/
def Gap4 : Prop :=
  OnBlockCharts fun p _ L c => ∀ bound, ∃ supported : Set ChartScales,
    (∀ᵐ s ∂(limitChartMeasure p c bound).map (fun z => (L.cut c z).1), s ∈ supported) ∧
    ∀ s ∈ supported, ∀ a, AlongKeys p c bound s a → ∀ i,
      Tendsto (fun j => givenKey p c bound j (a j) {z | ¬ SafeEntry p c j z i})
        atTop (𝓝 0)

theorem safe_agrees (h1 : Gap1) (h2 : Gap2)
    {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (c : FiniteChartCode)
    (j : ℕ) (z : Ω × MosaicMarks) (i : ℕ)
    (hf : EntryFacts p c j z i) (hs : SafeEntry p c j z i) :
    (finiteRest p c j z).2.2 i =
      canonicalTree (p.scale j) i (tapeOfEntry p c j z i, headerAt p c j z) := by
  cases he : entryAt p c j z i with
  | none => exact absent_agrees p c j z i he
  | some d =>
    rw [finiteRest_tree, he, Option.map_some, Option.getD_some,
      present_canonical p c j z i d he]
    obtain ⟨hg, hm⟩ := hf.2 d he
    obtain ⟨hp, hc⟩ := hs d he
    cases hd : d.fresh with
    | false => exact h2 _ _ _ _ _ hg hd hp hf.1 (hc hd) hm
    | true => exact h1 _ _ _ _ _ hg hd hp hm

theorem Gap2_plan (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) (h4 : Gap4) :
    CriticalFK.P564.Gap2 := by
  intro Ω _ p F L hp c hc bound
  obtain ⟨supported, hmass, hsafe⟩ := h4 Ω p F L hp c hc bound
  refine ⟨supported, hmass, ?_⟩
  intro s hs a ha i
  have hle : ∀ j, givenKey p c bound j (a j)
      {z | (finiteRest p c j z).2.2 i ≠
        canonicalTree (p.scale j) i (tapeOfEntry p c j z i, headerAt p c j z)} ≤
      givenKey p c bound j (a j) {z | ¬ SafeEntry p c j z i} := by
    intro j
    apply measure_mono_ae
    filter_upwards [entryFacts_cond p c (h3 Ω p F L hp c hc bound j i) (a j)] with z hz
    intro hne hsafe
    exact hne (safe_agrees h1 h2 p c j z i hz hsafe)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hsafe s hs a ha i) (fun _ => bot_le) hle

#print axioms safe_agrees
#print axioms Gap2_plan
end CriticalFK.P1190
