import CriticalFK.P369Budgets
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! P368. The lower comparison is a Borel event: a failure is a countable union, over a compact
exhaustion and two rational levels, of events "infinitely often". No hypotheses. -/
noncomputable section
open Set Filter MeasureTheory Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P368
open S17

instance window_locallyCompact (O : Window) : LocallyCompactSpace O :=
  O.isOpen.locallyCompactSpace

variable {Ω : Type*} {O : Window} {W : ℕ → Type*}

/-- A fixed compact exhaustion of the window. -/
def exhaustion (O : Window) : CompactExhaustion O := CompactExhaustion.choice O

/-- A cheap walk of level `j` in `K` whose ends have a large reference distance. -/
def BadWalk (E : PassageData Ω O W) (d : P02.Distance O) (c : ℝ≥0) (K : Set O)
    (q q' : ℝ≥0∞) (ω : Ω) (j : ℕ) (w : W j) : Prop :=
  E.available ω j w ∧ range (E.draw ω j w) ⊆ K ∧ E.cost ω j w ≤ q ∧
    q' ≤ (c : ℝ≥0∞) * d (E.draw ω j w 0, E.draw ω j w 1)

theorem factor_continuous (d : P02.Distance O) (c : ℝ≥0) :
    Continuous fun z : O × O => (c : ℝ≥0∞) * d z :=
  (ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp d.continuous

theorem not_lowerAt_iff (E : PassageData Ω O W) (d : P02.Distance O) (c : ℝ≥0) (ω : Ω) :
    ¬ LowerAt E d c ω ↔ ∃ (m : ℕ) (q q' : ℚ), ENNReal.ofReal q < ENNReal.ofReal q' ∧
      ∃ᶠ j in atTop, ∃ w : W j, BadWalk E d c (exhaustion O m)
        (ENNReal.ofReal q) (ENNReal.ofReal q') ω j w := by
  constructor
  · intro h
    simp only [LowerAt, not_forall, not_le] at h
    obtain ⟨r, w, K, x, y, hp, B, -, hlt⟩ := h
    obtain ⟨hr, hK, hx, hy, hav, h0, h1, hV⟩ := hp
    obtain ⟨q, -, hq1, hq2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hlt
    obtain ⟨q', -, hq1', hq2'⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hq2
    obtain ⟨V, hVo, hKV, hVc⟩ := exists_isOpen_superset_and_isCompact_closure hK
    obtain ⟨m, hm⟩ := (exhaustion O).exists_superset_of_isCompact hVc
    refine ⟨m, q, q', hq1', ?_⟩
    have hd : Tendsto (fun n => (c : ℝ≥0∞) *
        d (E.draw ω (r n) (w n) 0, E.draw ω (r n) (w n) 1)) atTop (𝓝 (c * d (x, y))) :=
      ((factor_continuous d c).tendsto (x, y)).comp (h0.prodMk_nhds h1)
    have he := (frequently_lt_of_liminf_lt (by isBoundedDefault) hq1).and_eventually
      ((hd.eventually (lt_mem_nhds hq2')).and (hV V hVo hKV))
    refine hr.tendsto_atTop.frequently (he.mono fun n hn => ⟨w n, hav n, ?_, hn.1.le, hn.2.1.le⟩)
    exact hn.2.2.trans (subset_closure.trans hm)
  · rintro ⟨m, q, q', hq, hf⟩ hL
    obtain ⟨r, hr, hw⟩ := extraction_of_frequently_atTop hf
    choose w hav hK hcost hdist using hw
    have hc : IsCompact (exhaustion O m ×ˢ exhaustion O m) :=
      ((exhaustion O).isCompact m).prod ((exhaustion O).isCompact m)
    obtain ⟨⟨x, y⟩, hxy, s, hs, hlim⟩ := hc.tendsto_subseq
      (x := fun n => (E.draw ω (r n) (w n) 0, E.draw ω (r n) (w n) 1))
      fun n => ⟨hK n (mem_range_self _), hK n (mem_range_self _)⟩
    have hp : Protected E ω (r ∘ s) (fun n => w (s n)) (exhaustion O m) x y :=
      ⟨hr.comp hs, (exhaustion O).isCompact m, hxy.1, hxy.2, fun n => hav (s n),
        (continuous_fst.tendsto _).comp hlim, (continuous_snd.tendsto _).comp hlim,
        fun V _ hV => Eventually.of_forall fun n => (hK (s n)).trans hV⟩
    have h1 := hL _ _ _ _ _ hp (q : ℝ).toNNReal (Eventually.of_forall fun n => hcost (s n))
    have h2 : liminf (fun n => E.cost ω ((r ∘ s) n) (w (s n))) atTop ≤ ENNReal.ofReal q :=
      liminf_le_of_frequently_le' (Frequently.of_forall fun n => hcost (s n))
    have h3 : ENNReal.ofReal q' ≤ (c : ℝ≥0∞) * d (x, y) :=
      ge_of_tendsto' (((factor_continuous d c).tendsto (x, y)).comp hlim) fun n => hdist (s n)
    exact absurd (h3.trans (h1.trans h2)) (not_le.2 hq)

theorem measurable_draw [MeasurableSpace Ω] {E : PassageData Ω O W} (hE : MeasurableReader E)
    (j : ℕ) (w : W j) : Measurable fun ω => E.draw ω j w :=
  ContinuousMap.measurable_iff_eval.2 (hE.2.2.2.1 j w)

theorem measurable_cost [MeasurableSpace Ω] {E : PassageData Ω O W} (hE : MeasurableReader E)
    (j : ℕ) (w : W j) : Measurable fun ω => E.cost ω j w :=
  ENNReal.measurable_ofReal.comp (((measurable_from_top (f := fun k : ℕ => (k : ℝ))).comp
    (hE.2.2.1 j w)).div_const _)

theorem measurable_eval {D : Ω → P02.Distance O} [MeasurableSpace Ω] (hD : Measurable D)
    {f g : Ω → O} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun ω => D ω (f ω, g ω) := by
  have hc : Continuous fun z : P02.Distance O × (O × O) => z.1 z.2 := continuous_eval
  exact hc.measurable.comp (hD.prodMk (hf.prodMk hg))

theorem measurableSet_badWalk [MeasurableSpace Ω] {E : PassageData Ω O W}
    (hE : MeasurableReader E) {D : Ω → P02.Distance O} (hD : Measurable D) (c : ℝ≥0)
    {K : Set O} (hK : IsClosed K) (q q' : ℝ≥0∞) (j : ℕ) (w : W j) :
    MeasurableSet {ω | BadWalk E (D ω) c K q q' ω j w} := by
  have h1 : MeasurableSet {ω | range (E.draw ω j w) ⊆ K} := by
    have h : IsClosed {γ : C(unitInterval, O) | range γ ⊆ K} := by
      have : {γ : C(unitInterval, O) | range γ ⊆ K} = ⋂ t, {γ | γ t ∈ K} := by
        ext γ
        simp [range_subset_iff]
      rw [this]
      exact isClosed_iInter fun t => hK.preimage (continuous_eval_const t)
    exact measurable_draw hE j w h.measurableSet
  have h2 : MeasurableSet {ω | E.cost ω j w ≤ q} :=
    measurableSet_le (measurable_cost hE j w) measurable_const
  have h3 : MeasurableSet {ω | q' ≤ (c : ℝ≥0∞) * D ω (E.draw ω j w 0, E.draw ω j w 1)} :=
    measurableSet_le measurable_const
      ((measurable_eval hD (hE.2.2.2.1 j w 0) (hE.2.2.2.1 j w 1)).const_mul _)
  exact (hE.2.1 j w).inter (h1.inter (h2.inter h3))

/-- The lower comparison is a Borel event; no assumption on the metric is needed. -/
theorem measurableSet_lowerAt [MeasurableSpace Ω] {E : PassageData Ω O W}
    (hE : MeasurableReader E) {D : Ω → P02.Distance O} (hD : Measurable D) (c : ℝ≥0) :
    MeasurableSet {ω | LowerAt E (D ω) c ω} := by
  rw [← MeasurableSet.compl_iff]
  have h : {ω | LowerAt E (D ω) c ω}ᶜ = ⋃ (m : ℕ) (q : ℚ) (q' : ℚ)
      (_ : ENNReal.ofReal q < ENNReal.ofReal q'), ⋂ N : ℕ, ⋃ (j : ℕ) (_ : N ≤ j) (w : W j),
        {ω | BadWalk E (D ω) c (exhaustion O m)
          (ENNReal.ofReal q) (ENNReal.ofReal q') ω j w} := by
    ext ω
    have := not_lowerAt_iff E (D ω) c ω
    simp only [frequently_atTop] at this
    simp only [mem_compl_iff, mem_iUnion, mem_iInter, exists_prop]
    exact this
  rw [h]
  have := hE.1
  refine .iUnion fun m => .iUnion fun q => .iUnion fun q' => .iUnion fun _ => .iInter fun N =>
    .iUnion fun j => .iUnion fun _ => .iUnion fun w => ?_
  exact measurableSet_badWalk hE hD c ((exhaustion O).isCompact m).isClosed _ _ j w

end CriticalFK.P368
