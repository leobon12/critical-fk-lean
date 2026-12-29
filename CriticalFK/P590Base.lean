import CriticalFK.P590Hyp
import CriticalFK.P966ActualMain

/-! P590: the base coordinates of the charts are tight, for both kinds of extractions. The proofs are those of
`P966ActualMain`, which use the extraction only through `Hyp`. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P590
open S08 I01 P1153 P1374
open P966 hiding box_finite ot_limit ot_bound ot_coord ot_disc ot_elapsed ot_time ot_sweep outer_at run_at degree_at ot_child actual_ot

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω}

section
variable (hp : Hyp p) (c : FiniteChartCode) (bound : ℕ)

include hp in
theorem box_finite : IsFiniteMeasure (boxLaw p c bound) := by
  have pp : IsProbabilityMeasure p.law := hp.prob
  refine ⟨?_⟩
  have := P657.seeds_probability
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  rw [boxLaw, Measure.restrict_apply_univ]
  have e : {z : Ω × MosaicMarks | boundedChartMarks c bound z.2} = univ ×ˢ {m | boundedChartMarks c bound m} := by ext; simp
  rw [e, Measure.prod_prod, measure_univ, one_mul]
  exact P1302.boundedMarks_finite c bound

include hp in
/-- Readings which converge along every sequence of realized charts are tight. -/
theorem ot_limit {E : Type} [TopologicalSpace E] [TopologicalSpace.MetrizableSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] [StandardBorelSpace E] [Nonempty E] (F : ℝ → PalmSample × MosaicMarks → E)
    (hF : ∀ P, Measurable (F P))
    (H : ∀ (q : PrimaryData Unit) m, Fine q () m → (∀ j, c.Realized (q.finite j ()) (q.scale j) m) →
      ∃ y, Tendsto (fun j => F (q.scale j) (q.finite j (), m)) atTop (𝓝 y)) :
    OT (fun j => finiteChartMeasure p c bound j) (fun j z => F (p.scale j) (p.finite j z.1, z.2)) := by
  have := box_finite hp c bound
  simp only [box_restrict]
  refine .of_tendsto (fun j => (P1115.event_measurable p c bound j (hp.meas j)).nullMeasurableSet)
    (fun j => ((hF _).comp (((hp.meas j).comp measurable_fst).prodMk measurable_snd)).aemeasurable) ?_
  filter_upwards [ae_restrict_of_ae (hp.nice.mono fun _ h => h.1)] with z hz
  exact along fun φ hφ hS => H (sub p z.1 φ) z.2 (hz.sub hφ.tendsto_atTop) fun j => (hS j).2

include hp in
/-- Readings which are bounded along every sequence of realized charts are tight. -/
theorem ot_bound (F : ℝ → PalmSample × MosaicMarks → ℝ) (hF : ∀ P, Measurable (F P))
    (H : ∀ (q : PrimaryData Unit) m, Fine q () m → (∀ j, c.Realized (q.finite j ()) (q.scale j) m) →
      ∃ B : ℝ, ∀ᶠ j in atTop, |F (q.scale j) (q.finite j (), m)| ≤ B) :
    OT (fun j => finiteChartMeasure p c bound j) (fun j z => F (p.scale j) (p.finite j z.1, z.2)) := by
  have := box_finite hp c bound
  simp only [box_restrict]
  refine .of_bounded (fun j => (P1115.event_measurable p c bound j (hp.meas j)).nullMeasurableSet)
    (fun j => ((hF _).comp (((hp.meas j).comp measurable_fst).prodMk measurable_snd)).aemeasurable) ?_
  filter_upwards [ae_restrict_of_ae (hp.nice.mono fun _ h => h.1)] with z hz
  exact along_bdd fun φ hφ hS => H (sub p z.1 φ) z.2 (hz.sub hφ.tendsto_atTop) fun j => (hS j).2

include hp in
theorem ot_coord (i) : OT (fun j => finiteChartMeasure p c bound j) fun j z => ((chartCoordinates c.key (p.finite j z.1) (p.scale j) z.2).Y i : ℝ) / p.scale j :=
  ot_limit hp c bound (fun P z => ((chartCoordinates c.key z.1 P z.2).Y i : ℝ) / P)
    (fun P => key_measurable c P fun k => (k.2.2.1 i : ℝ) / P)
    fun _ _ g hR => ⟨_, P1311.coordinate_limit g.good g.seeds g.marks (.of_forall hR) i⟩

include hp in
theorem ot_disc (i) : OT (fun j => finiteChartMeasure p c bound j) fun j z => ((chartCoordinates c.key (p.finite j z.1) (p.scale j) z.2).e i : ℝ) / p.scale j :=
  ot_limit hp c bound (fun P z => ((chartCoordinates c.key z.1 P z.2).e i : ℝ) / P)
    (fun P => (measurable_of_countable fun n : ℤ => (n : ℝ) / P).comp ((P1302.coordinates_measurable c P).2 i))
    fun _ _ g hR => ⟨_, P1311.discrepancy_limit g.good (.of_forall hR) i⟩

include hp in
theorem ot_elapsed (i) : OT (fun j => finiteChartMeasure p c bound j) fun j z =>
    ((chartCoordinates c.key (p.finite j z.1) (p.scale j) z.2).elapsed i : ℝ) / F05.peelingTime (p.scale j) :=
  ot_limit hp c bound (fun P z => ((chartCoordinates c.key z.1 P z.2).elapsed i : ℝ) / F05.peelingTime P)
    (fun P => (measurable_of_countable fun n : ℕ => (n : ℝ) / F05.peelingTime P).comp (P1302.elapsed_measurable c P i))
    fun q m g hR => by
      obtain ⟨y, hy⟩ := (word_limit g (adm_of c hR) i).1
      exact ⟨y, hy.congr fun j => by rw [P562.actualSweep_length c _ _ m (hR j) i]⟩

include hp in
theorem ot_time (i : ℕ) : OT (fun j => finiteChartMeasure p c bound j) fun j z =>
    ((actualSweep (p.finite j z.1) (p.scale j) c.key.requests z.2 i).length : ℝ) / F05.peelingTime (p.scale j) :=
  ot_limit hp c bound
    (fun P z => ((actualSweep z.1 P c.key.requests z.2 i).length : ℝ) / F05.peelingTime P)
    (fun P => by
      have := key_measurable c P fun k => ((keyWord c k i).length : ℝ) / F05.peelingTime P
      simpa only [P562.raw_key_word, List.length_map] using this)
    fun q m g hR => (word_limit g (adm_of c hR) i).1

include hp in
theorem ot_sweep (i : ℕ) : OT (fun j => finiteChartMeasure p c bound j) fun j z =>
    stepWordPath (p.scale j) ((actualSweep (p.finite j z.1) (p.scale j) c.key.requests z.2 i).map Prod.fst) :=
  ot_limit hp c bound
    (fun P z => stepWordPath P ((actualSweep z.1 P c.key.requests z.2 i).map Prod.fst))
    (fun P => by
      have := key_measurable c P fun k => stepWordPath P (keyWord c k i)
      simpa only [P562.raw_key_word] using this)
    fun q m g hR => (word_limit g (adm_of c hR) i).2

include hp in
theorem outer_at (n : ℕ) (hm : ∀ P : ℝ, Measurable fun z : PalmSample × MosaicMarks => chunkOuter z.1 P c.key.requests z.2 n) :
    OT (fun j => finiteChartMeasure p c bound j) fun j z =>
      (chunkOuter (p.finite j z.1) (p.scale j) c.key.requests z.2 n : ℝ) / p.scale j :=
  ot_limit hp c bound (fun P z => (chunkOuter z.1 P c.key.requests z.2 n : ℝ) / P)
    (fun P => (measurable_of_countable fun k : ℕ => (k : ℝ) / P).comp (hm P))
    fun _ _ g hR => (chunk_limits g (adm_of c hR) n).1

include hp in
theorem run_at (n : ℕ) (hm : ∀ P : ℝ, Measurable fun z : PalmSample × MosaicMarks =>
      runPath P (actualChunkRuns z.1 P c.key.requests z.2 n)) :
    OT (fun j => finiteChartMeasure p c bound j) fun j z =>
      runPath (p.scale j) (actualChunkRuns (p.finite j z.1) (p.scale j) c.key.requests z.2 n) :=
  ot_limit hp c bound (fun P z => runPath P (actualChunkRuns z.1 P c.key.requests z.2 n)) hm
    fun _ _ g hR => (chunk_limits g (adm_of c hR) n).2

include hp in
theorem degree_at (n : ℕ) (hm : ∀ P : ℝ, Measurable fun z : PalmSample × MosaicMarks => pieceDegree z.1 P c.key.requests z.2 n) :
    OT (fun j => finiteChartMeasure p c bound j) fun j z =>
      (pieceDegree (p.finite j z.1) (p.scale j) c.key.requests z.2 n : ℝ) / p.scale j :=
  ot_bound hp c bound (fun P z => (pieceDegree z.1 P c.key.requests z.2 n : ℝ) / P)
    (fun P => (measurable_of_countable fun k : ℕ => (k : ℝ) / P).comp (hm P))
    fun _ _ g hR => degree_bound g (adm_of c hR) n

include hp in
theorem ot_child (b) (i : Fin (compiledLayout c b).sweeps.length) (ε : ℝ≥0∞) (hε : 0 < ε) : ∃ C : ℝ, ∀ j, finiteChartMeasure p c bound j
    {z | ∃ e ∈ actualSweep (p.finite j z.1) (p.scale j) c.key.requests z.2 (compiledLayout c b).sweeps[i], C < |(e.2.2.1 : ℝ) / p.scale j|} ≤ ε :=
  by
    let top : RawChartKey c → ℕ := fun k => Finset.univ.sup fun n => ((k.1 b).1.1.1.2 i n).2.2.1
    have h := ot_bound hp c bound (fun P z => (top (rawChartKey c z.1 P z.2) : ℝ) / P)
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

include hp in
/-- **All readings of the charts of the actual maps are tight.** -/
theorem actual_ot : ActualOT c (fun j => finiteChartMeasure p c bound j) (fun j z => p.finite j z.1) (fun z => z.2) p.scale where
  coord := ot_coord hp c bound
  disc := ot_disc hp c bound
  elapsed := ot_elapsed hp c bound
  time := ot_time hp c bound
  sweep := ot_sweep hp c bound
  outer b i := outer_at hp c bound _ (outer_meas c b i)
  run b i := run_at hp c bound _ (run_meas c b i)
  child := ot_child hp c bound
  terminal b i := degree_at hp c bound _ (degree_meas c b i)
end


/-- The base coordinates of the actual joint laws are tight. -/
theorem base_tight (hp : Hyp p) (F : LocalReaders) (c : FiniteChartCode) (bound : ℕ) :
    IsTightMeasureSet (range fun j => (finiteChartJoint p F c bound j).map (P551.actualBase c)) := by
  have h := actual_ot hp c bound
  refine OT.tight_map ?_ (.prod (.pi fun b => (h.block hp.lim b).base _) (.prod (.prod (.pi fun i => ?_) (.prod
    (.pi fun i => ?_) (.pi h.sweep))) (.pi fun o => .pi fun i => .of_compact modeSet modeSet_compact fun j z =>
      cutMode_mem _ _ _ o i)))
  · unfold P551.actualBase P551.referenceBase
    fun_prop
  · by_cases hi : i < c.key.schema.first.length
    · simpa [finiteScales, hi] using h.coord ⟨i, hi⟩
    · simpa [finiteScales, hi] using OT.const (μ := fun j => finiteChartMeasure p c bound j) (0 : ℝ)
  · by_cases hi : i < c.key.schema.sweeps
    · simpa [finiteScales, hi] using h.elapsed ⟨i, hi⟩
    · simpa [finiteScales, hi] using OT.const (μ := fun j => finiteChartMeasure p c bound j) (0 : ℝ)

end CriticalFK.P590
