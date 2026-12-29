import CriticalFK.I01StatementsActualCharts

/-! Glue for 7.15 to 7.17 on the actual charts. After it T7.17 and E7.2 rest only
on `L7_15_readers` and `U7_4_factorization_actual`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.I01

theorem measurable_outsideOf (c : FiniteChartCode) : Measurable (outsideOf c) := by
  refine measurable_fst.prodMk ((measurable_pi_iff.2 fun b => ?_).prodMk
    (((measurable_pi_apply none).comp measurable_snd.fst).prodMk
      ((measurable_pi_apply none).comp measurable_snd.snd)))
  by_cases h : b < c.blocks
  · simp only [h, dite_true]
    exact (measurable_pi_apply _).comp measurable_snd.fst
  · simp only [h, dite_false]
    exact measurable_const

/-- Outside data and payloads of one marked chart, as in `chartActual`. -/
def chartRecord {Ω : Type} (L : BlockLimits Ω) (c : FiniteChartCode)
    (z : Ω × MosaicMarks) : OutsideData × (Fin c.blocks → BlockPayload) :=
  (outsideOf c (L.cut c z), fun b => (L.actual c b z).2)

section Setting
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {F : LocalReaders}
  {L : BlockLimits Ω} {R : ChartReaders} {c : FiniteChartCode}

theorem measurable_chartRecord (h : IsBlockExtraction p F L) :
    Measurable (chartRecord L c) :=
  ((measurable_outsideOf c).comp (h.2.2.2.2.1 c)).prodMk
    (measurable_pi_iff.2 fun b => (h.2.2.2.1 c b).snd)

theorem finite_limitChart (h : IsBlockExtraction p F L) (n : ℕ) :
    IsFiniteMeasure (limitChartMeasure p c n) := (h.2.2.2.2.2 c n).2.1

theorem finite_chartActual (h : IsBlockExtraction p F L) (n : ℕ) :
    IsFiniteMeasure (chartExperiment p L R c n).actual := by
  have := finite_limitChart (c := c) h n
  exact Measure.isFiniteMeasure_map _ _

omit [MeasurableSpace Ω] in
theorem entry_record (z : Ω × MosaicMarks) (b : Fin c.blocks) :
    (outsideOf c (L.cut c z)).2.1 b = (L.cut c z).2.1 (some b) := by
  simp [outsideOf]

theorem data_of (h : IsBlockExtraction p F L) (hR : IsChartReaders p L R)
    (hc : c.Separable) (n : ℕ) : S13.U7_4_data (chartExperiment p L R c n) := by
  obtain ⟨h1, h2, h3, h4, -⟩ := hR c hc
  have he : ∀ b, Measurable ((chartExperiment p L R c n).entry b) := fun b =>
    (measurable_pi_apply b.val).comp measurable_snd.fst
  refine ⟨⟨fun b => ?_, fun b => (h1 b).comp measurable_fst, he, h2, h4⟩, ?_, h3⟩
  · have := (h.2.2.1 c b).1
    exact (inferInstance : IsFiniteMeasure (L.reference c b))
  · exact h3.comp (measurable_fst.prodMk (measurable_pi_iff.2 fun b => (h2 b).comp
      (((measurable_pi_apply b).comp measurable_snd).prodMk ((he b).comp measurable_fst))))

theorem reconstruction_of (n : ℕ) :
    S13.L7_15_reconstruction (chartExperiment p L R c n) := .of_forall fun _ => rfl

/-- On the actual charts the record reads the actual tree and the actual parts. -/
theorem record_ae (hR : IsChartReaders p L R) (hc : c.Separable) (n : ℕ) :
    ∀ᵐ z ∂limitChartMeasure p c n,
      (chartExperiment p L R c n).treeChart (chartRecord L c z) =
        ((p.limit z.1).tree, (L.cut c z).1) ∧
      (chartExperiment p L R c n).read ((p.limit z.1).tree, (L.cut c z).1) =
        (chartExperiment p L R c n).observable (chartRecord L c z) := by
  filter_upwards [(hR c hc).2.2.2.2 n] with z hz
  obtain ⟨-, h2, h3, h4⟩ := hz
  have e : (fun b => R.project c b ((L.actual c b z).2,
      (outsideOf c (L.cut c z)).2.1 b)) = fun b => (L.cut c z).2.2 (some b) := by
    funext b
    rw [entry_record]
    exact h2 b
  constructor
  · change R.reconstruct c (outsideOf c (L.cut c z), fun b => R.project c b
      ((L.actual c b z).2, (outsideOf c (L.cut c z)).2.1 b)) = _
    rw [e]
    exact h3
  · change R.read c _ = (outsideOf c (L.cut c z), fun b => R.project c b
      ((L.actual c b z).2, (outsideOf c (L.cut c z)).2.1 b))
    rw [e]
    exact h4

end Setting

/-- Two observations which determine each other generate the same completion. -/
theorem completedSigma_eq {Ω Y Z : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    [MeasurableSpace Z] (μ : Measure Ω) {f : Ω → Y} {g : Ω → Z} {u : Y → Z} {v : Z → Y}
    (hu : Measurable u) (hv : Measurable v) (h : ∀ᵐ ω ∂μ, u (f ω) = g ω)
    (h' : ∀ᵐ ω ∂μ, v (g ω) = f ω) :
    S13.completedObservationSigma μ f = S13.completedObservationSigma μ g := by
  unfold S13.completedObservationSigma
  congr 1
  ext A
  constructor
  · rintro ⟨B, hB, hA⟩
    refine ⟨v ⁻¹' B, hv hB, ?_⟩
    filter_upwards [hA, h'] with ω h1 h2
    rw [h1, mem_preimage, h2]
  · rintro ⟨B, hB, hA⟩
    refine ⟨u ⁻¹' B, hu hB, ?_⟩
    filter_upwards [hA, h] with ω h1 h2
    rw [h1, mem_preimage, h2]

theorem U7_4_data_actual_of : U7_4_data_actual :=
  fun _ _ _ _ _ h _ hR _ hc n => data_of h hR hc n

theorem L7_15_reconstruction_actual_of : L7_15_reconstruction_actual :=
  fun _ _ _ _ _ _ _ _ _ _ n => reconstruction_of n

theorem L7_15_actual_of : L7_15_actual :=
  fun _ _ _ _ _ h _ hR _ hc n => S13.L7_15_of _ (data_of h hR hc n) (reconstruction_of n)

theorem U7_4_projection_sigma_actual_of : U7_4_projection_sigma_actual := by
  intro Ω _ p F L h R hR c hc n
  have hd := data_of h hR hc n
  have hobs : Measurable (chartExperiment p L R c n).observable :=
    measurable_fst.prodMk (F08.measurable_readings _ hd.1.2.2.2.1 _ hd.1.2.2.1)
  have key : ∀ᵐ z ∂(chartExperiment p L R c n).actual, (chartExperiment p L R c n).read
      ((chartExperiment p L R c n).treeChart z) = (chartExperiment p L R c n).observable z := by
    refine (ae_map_iff (measurable_chartRecord h).aemeasurable
      (measurableSet_eq_fun (hd.1.2.2.2.2.comp hd.2.1) hobs)).2 ?_
    filter_upwards [record_ae hR hc n] with z hz
    change (chartExperiment p L R c n).read ((chartExperiment p L R c n).treeChart
      (chartRecord L c z)) = (chartExperiment p L R c n).observable (chartRecord L c z)
    rw [hz.1, hz.2]
  exact ⟨hd.1.2.2.2.2, key, completedSigma_eq _ hd.1.2.2.2.2 hd.2.2 key
    (.of_forall fun _ => rfl)⟩

theorem ChartExperimentActual_of : ChartExperimentActual := by
  intro Ω _ p F L h R hR c hc n
  have hd := data_of h hR hc n
  change ((limitChartMeasure p c n).map (chartRecord L c)).map _ = _
  rw [Measure.map_map (hd.2.1.prodMk measurable_snd) (measurable_chartRecord h)]
  refine Measure.map_congr ?_
  filter_upwards [record_ae hR hc n] with z hz
  exact Prod.ext hz.1 rfl

theorem T7_17_actual_of (hf : U7_4_factorization_actual) : T7_17_actual := by
  intro Ω _ p F L h R hR c hc n
  have := finite_chartActual (R := R) (c := c) h n
  exact S13.T7_17_of _ (data_of h hR hc n) (L7_15_actual_of Ω p F L h R hR c hc n)
    (U7_4_projection_sigma_actual_of Ω p F L h R hR c hc n) (hf Ω p F L h R hR c hc n)

instance productKernel_markov {B : ℕ} {X Y S U I G : Type} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace S] [MeasurableSpace U] [MeasurableSpace I]
    [MeasurableSpace G] [StandardBorelSpace U] [Nonempty U] [StandardBorelSpace G]
    (D : S13.ChartExperiment B X Y S U I G) : IsMarkovKernel D.productKernel := by
  unfold S13.ChartExperiment.productKernel
  split_ifs with h
  · infer_instance
  · infer_instance

theorem E7_2_actual_of (ht : T7_17_actual) : E7_2_actual := by
  intro Ω _ p F L h R hR c hc n
  have hj := ChartExperimentActual_of Ω p F L h R hR c hc n
  have key : S13.E7_2 (chartExperiment p L R c n) := by
    intro A hA V hV
    have := finite_chartActual (R := R) (c := c) h n
    have : IsFiniteMeasure (chartExperiment p L R c n).joint := Measure.isFiniteMeasure_map _ _
    conv_lhs => rw [(ht Ω p F L h R hR c hc n).2]
    exact Measure.compProd_apply_prod hA (MeasurableSet.univ_pi hV)
  refine ⟨key, fun A hA V hV => ?_⟩
  rw [← hj]
  exact key A hA V hV

theorem U7_4_common_versions_actual_of : U7_4_common_versions_actual := by
  intro Ω _ p F L h R hR
  refine ⟨fun t => L.reference t.1 t.2,
    fun t => if t.1.Separable then R.project t.1 t.2 else fun _ _ => S12.emptyPrimary,
    fun t => (h.2.2.1 t.1 t.2).1, fun t => ?_, fun k b => ⟨rfl, ?_⟩⟩
  · by_cases hc : t.1.Separable
    · simpa only [hc, ite_true] using (hR t.1 hc).2.1 t.2
    · simpa only [hc, ite_false] using measurable_const
  · have hk : (chartLocalType k b).1.Separable := k.1.2
    change _ = ite _ _ _
    rw [ite_eq_left hk]
    rfl

theorem T7_17_common_actual_of (ht : T7_17_actual) : T7_17_common_actual :=
  fun Ω _ p F L h R hR => ⟨U7_4_common_versions_actual_of Ω p F L h R hR,
    fun k => ht Ω p F L h R hR k.1.val k.1.2 k.2⟩

/-- The four separate Borel maps give the readers of L7.15. -/
theorem L7_15_readers_of (hs : ScaleParameterActual) (hg : L7_15_projector_exists_actual)
    (hr : TreeChartReconstruct) (hq : TreeChartRead) : L7_15_readers := by
  intro Ω _ p F L h
  have hg' : ∀ (c : FiniteChartCode) (b : Fin c.blocks) (i : ℕ), ∃ g, c.Separable →
      Measurable g ∧ ∀ᵐ z ∂allChartMeasure p c,
        g ((L.actual c b z).2, (L.cut c z).2.1 (some b)) = (L.cut c z).2.2 (some b) i := by
    intro c b i
    by_cases hc : c.Separable
    · obtain ⟨g, h1, h2⟩ := hg Ω p F L h c hc b i
      exact ⟨g, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨fun _ => S12.emptyPrimary, fun hc' => absurd hc' hc⟩
  choose g hg' using hg'
  have hr' : ∀ c : FiniteChartCode, ∃ f : OutsideData × (Fin c.blocks → TreeArray) → ChartInput,
      c.Separable → Measurable f ∧ ∀ᵐ z ∂allChartMeasure p c,
        f (outsideOf c (L.cut c z), fun b => (L.cut c z).2.2 (some b)) =
          ((p.limit z.1).tree, (L.cut c z).1) := by
    intro c
    by_cases hc : c.Separable
    · obtain ⟨f, hf⟩ := hr Ω p F L h c hc
      exact ⟨f, fun _ => hf⟩
    · exact ⟨fun x => (S12.emptyPrimary, x.1.1), fun hc' => absurd hc' hc⟩
  choose f hf using hr'
  have hq' : ∀ c : FiniteChartCode, ∃ q : ChartInput → OutsideData × (Fin c.blocks → TreeArray),
      c.Separable → Measurable q ∧ ∀ᵐ z ∂allChartMeasure p c,
        q ((p.limit z.1).tree, (L.cut c z).1) =
          (outsideOf c (L.cut c z), fun b => (L.cut c z).2.2 (some b)) := by
    intro c
    by_cases hc : c.Separable
    · obtain ⟨q, hq⟩ := hq Ω p F L (Or.inl h.1.1) h.1.2 h.2.1.1 h.2.1.2 h.2.2.1 h.2.2.2 c hc
      exact ⟨q, fun _ => hq⟩
    · exact ⟨fun x => ((x.2, fun _ _ => freshMode, fun _ => freshMode,
        fun _ => S12.emptyPrimary), fun _ _ => S12.emptyPrimary), fun hc' => absurd hc' hc⟩
  choose q hq' using hq'
  refine ⟨⟨fun c b u i => g c b i u, f, q⟩, fun c hc => ⟨(hs Ω p F L h c hc).1,
    fun b => measurable_pi_iff.2 fun i => (hg' c b i hc).1, (hf c hc).1, (hq' c hc).1,
    fun n => ?_⟩⟩
  have h1 := (ae_allCharts p c _).1 (hs Ω p F L h c hc).2 n
  have h2 : ∀ᵐ z ∂limitChartMeasure p c n, ∀ b i,
      g c b i ((L.actual c b z).2, (L.cut c z).2.1 (some b)) = (L.cut c z).2.2 (some b) i :=
    ae_all_iff.2 fun b => ae_all_iff.2 fun i => (ae_allCharts p c _).1 (hg' c b i hc).2 n
  have h3 := (ae_allCharts p c _).1 (hf c hc).2 n
  have h4 := (ae_allCharts p c _).1 (hq' c hc).2 n
  filter_upwards [h1, h2, h3, h4] with z z1 z2 z3 z4
  exact ⟨z1, fun b => funext fun i => z2 b i, z3, z4⟩

end CriticalFK.I01
