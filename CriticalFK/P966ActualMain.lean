import CriticalFK.P966Sizes
import CriticalFK.P1115
import CriticalFK.P1302Sizes

/-! P966: the base coordinates of the charts of the actual maps are tight. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P966
open S08 I01 P1153 P1374

/-- A bound along every subsequence of an event gives the hypothesis of `OT.of_bounded`. -/
theorem along_bdd {S : ℕ → Prop} {h : ℕ → ℝ}
    (H : ∀ φ : ℕ → ℕ, StrictMono φ → (∀ j, S (φ j)) → ∃ B : ℝ, ∀ᶠ j in atTop, |h (φ j)| ≤ B) :
    ∃ B : ℝ, ∀ᶠ j in atTop, S j → |h j| ≤ B := by
  by_cases hf : {j | S j}.Finite
  · obtain ⟨B, hB⟩ := hf.bddAbove
    refine ⟨0, ?_⟩
    filter_upwards [eventually_gt_atTop B] with j hj hs
    exact absurd (hB hs) (by omega)
  · have hi : {j | S j}.Infinite := hf
    obtain ⟨B, hB⟩ := H (Nat.nth S) (Nat.nth_strictMono hi) (Nat.nth_mem_of_infinite hi)
    obtain ⟨N, hN⟩ := eventually_atTop.1 hB
    refine ⟨B, ?_⟩
    filter_upwards [eventually_ge_atTop (Nat.nth S N)] with j hj hs
    have h1 := hN (Nat.count S j) ((Nat.nth_strictMono hi).le_iff_le.1 (by rwa [Nat.nth_count hs]))
    rwa [Nat.nth_count hs] at h1

section
variable (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) {Ω : Type} [MeasurableSpace Ω]
  {p : PrimaryData Ω} (hp : IsMarkedPrimaryExtraction p) (c : FiniteChartCode) (bound : ℕ)

/-- The good samples with bounded marks. -/
def boxLaw (p : PrimaryData Ω) (c : FiniteChartCode) (bound : ℕ) : Measure (Ω × MosaicMarks) :=
  (p.law.prod mosaicMarkLaw).restrict {z | boundedChartMarks c bound z.2}

theorem box_set : MeasurableSet {z : Ω × MosaicMarks | boundedChartMarks c bound z.2} :=
  measurableSet_setOfPred.2 ((P1115.bounded_measurable c bound).comp measurable_snd)

theorem box_restrict (j : ℕ) : finiteChartMeasure p c bound j = (boxLaw p c bound).restrict (finiteChartEvent p c bound j) := by
  rw [boxLaw, Measure.restrict_restrict_of_subset fun z hz => hz.1]; rfl

include hp in
theorem box_finite : IsFiniteMeasure (boxLaw p c bound) := by
  have pp : IsProbabilityMeasure p.law := hp.1.2.2.1.1
  refine ⟨?_⟩
  have := P657.seeds_probability
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  rw [boxLaw, Measure.restrict_apply_univ]
  have e : {z : Ω × MosaicMarks | boundedChartMarks c bound z.2} = univ ×ˢ {m | boundedChartMarks c bound m} := by ext; simp
  rw [e, Measure.prod_prod, measure_univ, one_mul]
  exact P1302.boundedMarks_finite c bound

include h1 h3 hp in
/-- Readings which converge along every sequence of realized charts are tight. -/
theorem ot_limit {E : Type} [TopologicalSpace E] [TopologicalSpace.MetrizableSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] [StandardBorelSpace E] [Nonempty E] (F : ℝ → PalmSample × MosaicMarks → E)
    (hF : ∀ P, Measurable (F P))
    (H : ∀ (q : PrimaryData Unit) m, Fine q () m → (∀ j, c.Realized (q.finite j ()) (q.scale j) m) →
      ∃ y, Tendsto (fun j => F (q.scale j) (q.finite j (), m)) atTop (𝓝 y)) :
    OT (fun j => finiteChartMeasure p c bound j) (fun j z => F (p.scale j) (p.finite j z.1, z.2)) := by
  have := box_finite hp c bound
  simp only [box_restrict]
  refine .of_tendsto (fun j => (P1115.event_measurable p c bound j (hp.1.2.1 j).2.1).nullMeasurableSet)
    (fun j => ((hF _).comp (((hp.1.2.1 j).2.1.comp measurable_fst).prodMk measurable_snd)).aemeasurable) ?_
  filter_upwards [ae_restrict_of_ae (fine_ae h1 h3 hp)] with z hz
  exact along fun φ hφ hS => H (sub p z.1 φ) z.2 (hz.sub hφ.tendsto_atTop) fun j => (hS j).2

include h1 h3 hp in
/-- Readings which are bounded along every sequence of realized charts are tight. -/
theorem ot_bound (F : ℝ → PalmSample × MosaicMarks → ℝ) (hF : ∀ P, Measurable (F P))
    (H : ∀ (q : PrimaryData Unit) m, Fine q () m → (∀ j, c.Realized (q.finite j ()) (q.scale j) m) →
      ∃ B : ℝ, ∀ᶠ j in atTop, |F (q.scale j) (q.finite j (), m)| ≤ B) :
    OT (fun j => finiteChartMeasure p c bound j) (fun j z => F (p.scale j) (p.finite j z.1, z.2)) := by
  have := box_finite hp c bound
  simp only [box_restrict]
  refine .of_bounded (fun j => (P1115.event_measurable p c bound j (hp.1.2.1 j).2.1).nullMeasurableSet)
    (fun j => ((hF _).comp (((hp.1.2.1 j).2.1.comp measurable_fst).prodMk measurable_snd)).aemeasurable) ?_
  filter_upwards [ae_restrict_of_ae (fine_ae h1 h3 hp)] with z hz
  exact along_bdd fun φ hφ hS => H (sub p z.1 φ) z.2 (hz.sub hφ.tendsto_atTop) fun j => (hS j).2

instance : Nonempty S12.SidePath := ⟨⟨fun _ => 0, IsCadlag.const⟩⟩

/-- Every function of the raw key is measurable in the sample. -/
theorem key_measurable {E : Type} [MeasurableSpace E] (P : ℝ) (f : RawChartKey c → E) :
    Measurable fun z : PalmSample × MosaicMarks => f (rawChartKey c z.1 P z.2) :=
  (measurable_of_countable f).comp (P564.rawChartKey_measurable c P)

theorem key_outer (x : PalmSample) (P : ℝ) (m : MosaicMarks) (b) (i : Fin (compiledLayout c b).chunks.length) :
    ((rawChartKey c x P m).1 b).1.1.2.1 i = chunkOuter x P c.key.requests m (compiledLayout c b).chunks[i].val := by
  unfold rawChartKey actualBlockAtom actualReferenceRaw chunkOuter; rfl

theorem key_run (x : PalmSample) (P : ℝ) (m : MosaicMarks) (b) (i : Fin (compiledLayout c b).chunks.length) :
    ((rawChartKey c x P m).1 b).1.1.2.2 i = actualChunkRuns x P c.key.requests m (compiledLayout c b).chunks[i].val := by
  unfold rawChartKey actualBlockAtom actualReferenceRaw; rfl

theorem key_degree (x : PalmSample) (P : ℝ) (m : MosaicMarks) (b) (i : Fin (compiledLayout c b).terminals.length) :
    (((rawChartKey c x P m).1 b).2 i).1 = pieceDegree x P c.key.requests m (compiledLayout c b).terminals[i] := by
  unfold rawChartKey actualBlockAtom pieceDegree; rfl

theorem adm_of {q : PrimaryData Unit} {m} (hR : ∀ j, c.Realized (q.finite j ()) (q.scale j) m) :
    Adm q () m c.key.requests := .of_forall fun j => (hR j).1

include h1 h3 hp in
theorem ot_coord (i) : OT (fun j => finiteChartMeasure p c bound j) fun j z => ((chartCoordinates c.key (p.finite j z.1) (p.scale j) z.2).Y i : ℝ) / p.scale j :=
  ot_limit h1 h3 hp c bound (fun P z => ((chartCoordinates c.key z.1 P z.2).Y i : ℝ) / P)
    (fun P => key_measurable c P fun k => (k.2.2.1 i : ℝ) / P)
    fun _ _ g hR => ⟨_, P1311.coordinate_limit g.good g.seeds g.marks (.of_forall hR) i⟩

include h1 h3 hp in
theorem ot_disc (i) : OT (fun j => finiteChartMeasure p c bound j) fun j z => ((chartCoordinates c.key (p.finite j z.1) (p.scale j) z.2).e i : ℝ) / p.scale j :=
  ot_limit h1 h3 hp c bound (fun P z => ((chartCoordinates c.key z.1 P z.2).e i : ℝ) / P)
    (fun P => (measurable_of_countable fun n : ℤ => (n : ℝ) / P).comp ((P1302.coordinates_measurable c P).2 i))
    fun _ _ g hR => ⟨_, P1311.discrepancy_limit g.good (.of_forall hR) i⟩

include h1 h3 hp in
theorem ot_elapsed (i) : OT (fun j => finiteChartMeasure p c bound j) fun j z =>
    ((chartCoordinates c.key (p.finite j z.1) (p.scale j) z.2).elapsed i : ℝ) / F05.peelingTime (p.scale j) :=
  ot_limit h1 h3 hp c bound (fun P z => ((chartCoordinates c.key z.1 P z.2).elapsed i : ℝ) / F05.peelingTime P)
    (fun P => (measurable_of_countable fun n : ℕ => (n : ℝ) / F05.peelingTime P).comp (P1302.elapsed_measurable c P i))
    fun q m g hR => by
      obtain ⟨y, hy⟩ := (word_limit g (adm_of c hR) i).1
      exact ⟨y, hy.congr fun j => by rw [P562.actualSweep_length c _ _ m (hR j) i]⟩

include h1 h3 hp in
theorem ot_time (i : ℕ) : OT (fun j => finiteChartMeasure p c bound j) fun j z =>
    ((actualSweep (p.finite j z.1) (p.scale j) c.key.requests z.2 i).length : ℝ) / F05.peelingTime (p.scale j) :=
  ot_limit h1 h3 hp c bound
    (fun P z => ((actualSweep z.1 P c.key.requests z.2 i).length : ℝ) / F05.peelingTime P)
    (fun P => by
      have := key_measurable c P fun k => ((keyWord c k i).length : ℝ) / F05.peelingTime P
      simpa only [P562.raw_key_word, List.length_map] using this)
    fun q m g hR => (word_limit g (adm_of c hR) i).1

include h1 h3 hp in
theorem ot_sweep (i : ℕ) : OT (fun j => finiteChartMeasure p c bound j) fun j z =>
    stepWordPath (p.scale j) ((actualSweep (p.finite j z.1) (p.scale j) c.key.requests z.2 i).map Prod.fst) :=
  ot_limit h1 h3 hp c bound
    (fun P z => stepWordPath P ((actualSweep z.1 P c.key.requests z.2 i).map Prod.fst))
    (fun P => by
      have := key_measurable c P fun k => stepWordPath P (keyWord c k i)
      simpa only [P562.raw_key_word] using this)
    fun q m g hR => (word_limit g (adm_of c hR) i).2

include h1 h3 hp in
theorem outer_at (n : ℕ) (hm : ∀ P : ℝ, Measurable fun z : PalmSample × MosaicMarks => chunkOuter z.1 P c.key.requests z.2 n) :
    OT (fun j => finiteChartMeasure p c bound j) fun j z =>
      (chunkOuter (p.finite j z.1) (p.scale j) c.key.requests z.2 n : ℝ) / p.scale j :=
  ot_limit h1 h3 hp c bound (fun P z => (chunkOuter z.1 P c.key.requests z.2 n : ℝ) / P)
    (fun P => (measurable_of_countable fun k : ℕ => (k : ℝ) / P).comp (hm P))
    fun _ _ g hR => (chunk_limits g (adm_of c hR) n).1

include h1 h3 hp in
theorem run_at (n : ℕ) (hm : ∀ P : ℝ, Measurable fun z : PalmSample × MosaicMarks =>
      runPath P (actualChunkRuns z.1 P c.key.requests z.2 n)) :
    OT (fun j => finiteChartMeasure p c bound j) fun j z =>
      runPath (p.scale j) (actualChunkRuns (p.finite j z.1) (p.scale j) c.key.requests z.2 n) :=
  ot_limit h1 h3 hp c bound (fun P z => runPath P (actualChunkRuns z.1 P c.key.requests z.2 n)) hm
    fun _ _ g hR => (chunk_limits g (adm_of c hR) n).2

include h1 h3 hp in
theorem degree_at (n : ℕ) (hm : ∀ P : ℝ, Measurable fun z : PalmSample × MosaicMarks => pieceDegree z.1 P c.key.requests z.2 n) :
    OT (fun j => finiteChartMeasure p c bound j) fun j z =>
      (pieceDegree (p.finite j z.1) (p.scale j) c.key.requests z.2 n : ℝ) / p.scale j :=
  ot_bound h1 h3 hp c bound (fun P z => (pieceDegree z.1 P c.key.requests z.2 n : ℝ) / P)
    (fun P => (measurable_of_countable fun k : ℕ => (k : ℝ) / P).comp (hm P))
    fun _ _ g hR => degree_bound g (adm_of c hR) n

theorem outer_meas (b) (i : Fin (compiledLayout c b).chunks.length) (P : ℝ) : Measurable fun z : PalmSample × MosaicMarks =>
    chunkOuter z.1 P c.key.requests z.2 (compiledLayout c b).chunks[i].val := by
  simp only [← key_outer]
  exact key_measurable c P fun k => (k.1 b).1.1.2.1 i

theorem run_meas (b) (i : Fin (compiledLayout c b).chunks.length) (P : ℝ) : Measurable fun z : PalmSample × MosaicMarks =>
    runPath P (actualChunkRuns z.1 P c.key.requests z.2 (compiledLayout c b).chunks[i].val) := by
  simp only [← key_run]
  exact key_measurable c P fun k => runPath P ((k.1 b).1.1.2.2 i)

theorem degree_meas (b) (i : Fin (compiledLayout c b).terminals.length) (P : ℝ) : Measurable fun z : PalmSample × MosaicMarks =>
    pieceDegree z.1 P c.key.requests z.2 (compiledLayout c b).terminals[i] := by
  simp only [← key_degree]
  exact key_measurable c P fun k => ((k.1 b).2 i).1

include h1 h3 hp in
theorem ot_child (b) (i : Fin (compiledLayout c b).sweeps.length) (ε : ℝ≥0∞) (hε : 0 < ε) : ∃ C : ℝ, ∀ j, finiteChartMeasure p c bound j
    {z | ∃ e ∈ actualSweep (p.finite j z.1) (p.scale j) c.key.requests z.2 (compiledLayout c b).sweeps[i], C < |(e.2.2.1 : ℝ) / p.scale j|} ≤ ε :=
  by
    let top : RawChartKey c → ℕ := fun k => Finset.univ.sup fun n => ((k.1 b).1.1.1.2 i n).2.2.1
    have h := ot_bound h1 h3 hp c bound (fun P z => (top (rawChartKey c z.1 P z.2) : ℝ) / P)
      (fun P => key_measurable c P fun k => (top k : ℝ) / P) fun q m g hR => by
        obtain ⟨C, hC⟩ := child_bound g (h := c.key.requests) (compiledLayout c b).sweeps[i]
        refine ⟨max C 0, ?_⟩
        filter_upwards [hC, g.good.scale.eventually_gt_atTop 0] with j h4 hP
        rw [abs_of_nonneg (by positivity), div_le_iff₀ hP]
        have h5 : top (rawChartKey c (q.finite j ()) (q.scale j) m) ≤ ⌊max C 0 * q.scale j⌋₊ := by
          refine Finset.sup_le fun n _ => Nat.le_floor ?_
          have h6 := h4 _ (List.getElem_mem n.2)
          rw [abs_of_nonneg (by positivity), div_le_iff₀ hP] at h6
          exact h6.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hP.le)
        exact (Nat.cast_le.2 h5).trans (Nat.floor_le (by positivity))
    obtain ⟨K, hK, hj⟩ := h ε hε
    obtain ⟨C, hC⟩ := hK.isBounded.exists_norm_le
    refine ⟨max C 0, fun j => (measure_mono fun z hz hz' => ?_).trans (hj j)⟩
    obtain ⟨e, he, h7⟩ := hz
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem he
    have h8 := hC _ hz'
    have h9 : (actualSweep (p.finite j z.1) (p.scale j) c.key.requests z.2 (compiledLayout c b).sweeps[i])[n].2.2.1 ≤
        top (rawChartKey c (p.finite j z.1) (p.scale j) z.2) :=
      Finset.le_sup (f := fun n => (((rawChartKey c (p.finite j z.1) (p.scale j) z.2).1 b).1.1.1.2 i n).2.2.1)
        (Finset.mem_univ (⟨n, hn⟩ : Fin _))
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Nat.cast_nonneg _)] at h8
    rw [abs_div, abs_of_nonneg (Nat.cast_nonneg _)] at h7
    have := div_le_div_of_nonneg_right (Nat.cast_le (α := ℝ).2 h9) (abs_nonneg (p.scale j))
    linarith [le_max_left C 0]

include h1 h3 hp in
/-- **All readings of the charts of the actual maps are tight.** -/
theorem actual_ot : ActualOT c (fun j => finiteChartMeasure p c bound j) (fun j z => p.finite j z.1) (fun z => z.2) p.scale where
  coord := ot_coord h1 h3 hp c bound
  disc := ot_disc h1 h3 hp c bound
  elapsed := ot_elapsed h1 h3 hp c bound
  time := ot_time h1 h3 hp c bound
  sweep := ot_sweep h1 h3 hp c bound
  outer b i := outer_at h1 h3 hp c bound _ (outer_meas c b i)
  run b i := run_at h1 h3 hp c bound _ (run_meas c b i)
  child := ot_child h1 h3 hp c bound
  terminal b i := degree_at h1 h3 hp c bound _ (degree_meas c b i)
end

/-- **The actual half of `P551.Gap5`.** -/
theorem actualBaseTight (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : P551.ActualBaseTight :=
  actualTight_of fun _ _ _ hp c bound => actual_ot h1 h3 hp c bound

end CriticalFK.P966
