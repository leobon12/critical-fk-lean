import CriticalFK.P551Readouts
import CriticalFK.P551Marks
import CriticalFK.I01StatementsPrimary

noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P551
open I01

abbrev CallerCode := Σ k : ℕ, Σ M : ST1.F (ST4.size k), FanCaller (ST1.representative M)
instance : MeasurableSpace CallerCode := ⊤
instance : DiscreteMeasurableSpace CallerCode := ⟨fun _ => trivial⟩
instance : MeasurableSpace (Option CallerCode) := ⊤
instance : DiscreteMeasurableSpace (Option CallerCode) := ⟨fun _ => trivial⟩
instance : MeasurableSpace (Option (Bool × Bool)) := ⊤
instance : DiscreteMeasurableSpace (Option (Bool × Bool)) := ⟨fun _ => trivial⟩

def entryCode (c : FiniteChartCode) (P : ℝ) (b : Option (Fin c.blocks)) (i : ℕ)
    (z : PalmSample × MosaicMarks) : Option CallerCode :=
  (cutEntry c z.1 P z.2 b i).map fun d => ⟨z.1.1,z.1.2.1.1.1,d⟩

def readMode (o : Option CallerCode) (u : Seeds) : EntryMode :=
  match o with
  | none => freshMode
  | some ⟨_,M,c⟩ => callerMode (⟨M,ST1.cornerMarks _⟩,u) c

def readTree (o : Option CallerCode) (u : Seeds) (P : ℝ) : S12.PrimaryInput :=
  match o with
  | none => S12.emptyPrimary
  | some ⟨_,M,c⟩ => callerTree (⟨M,ST1.cornerMarks _⟩,u) c P (pairAreaUnit P)

/-- Discrete selection and finite coordinates, before evaluating continuation trees. -/
def FiniteCompilerBorel : Prop :=
  ∀ (c : FiniteChartCode) (P : ℝ),
    Measurable (fun z : PalmSample × MosaicMarks => c.Realized z.1 P z.2) ∧
    Measurable (fun z : PalmSample × MosaicMarks => finiteScales c z.1 P z.2) ∧
    (∀ b, Measurable (fun z : PalmSample × MosaicMarks => actualBlockAtom c b z.1 P z.2) ∧
      Measurable (fun z : PalmSample × MosaicMarks => actualBlockSeeds c b z.1 P z.2)) ∧
    ∀ b i, Measurable (entryCode c P b i) ∧
      Measurable (fun z : PalmSample × MosaicMarks => cutSign c z.1 P z.2 b i)

theorem palmSeeds_measurable : Measurable (fun x : PalmSample => x.2.1.2) := by
  apply P191.measurable_sigma_out
  intro k
  exact measurable_snd.comp measurable_fst

theorem readMode_measurable (hfan : SeededFanBorel) :
    Measurable (fun z : Option CallerCode × Seeds => readMode z.1 z.2) := by
  apply measurable_from_prod_countable_right
  rintro (_ | ⟨k,M,c⟩)
  · exact measurable_const
  · exact (hfan k ⟨M,ST1.cornerMarks _⟩ c 1 1).1

theorem signedMode_measurable :
    Measurable (fun z : Option (Bool × Bool) × EntryMode => signedMode z.1 z.2) := by
  apply measurable_from_prod_countable_right
  intro s
  exact measurable_fst.prodMk (((measurable_of_countable s.getD).comp
    measurable_snd.fst).prodMk measurable_snd.snd)

theorem readTree_measurable (hfan : SeededFanBorel) (P : ℝ) :
    Measurable (fun z : Option CallerCode × Seeds => readTree z.1 z.2 P) := by
  apply measurable_from_prod_countable_right
  rintro (_ | ⟨k,M,c⟩)
  · exact measurable_const
  · exact (hfan k ⟨M,ST1.cornerMarks _⟩ c P (pairAreaUnit P)).2.1

theorem readMode_entry (c : FiniteChartCode) (P : ℝ) (b : Option (Fin c.blocks))
    (i : ℕ) (z : PalmSample × MosaicMarks) :
    readMode (entryCode c P b i z) z.1.2.1.2 =
      ((cutEntry c z.1 P z.2 b i).map (callerMode z.1.2.1)).getD freshMode := by
  unfold entryCode
  cases cutEntry c z.1 P z.2 b i <;> rfl

theorem callerTree_canonical (hfan : SeededFanBorel) {k : ℕ} (y : ST1.Sample (ST4.size k)) (u : Seeds)
    (c : FanCaller (ST1.representative y.1)) (P unit : ℝ) :
    callerTree (⟨y.1,ST1.cornerMarks _⟩,u) c P unit = callerTree (y,u) c P unit :=
  (hfan k y c P unit).2.2.2 u

theorem readTree_entry (hfan : SeededFanBorel) (c : FiniteChartCode) (P : ℝ) (b : Option (Fin c.blocks))
    (i : ℕ) (z : PalmSample × MosaicMarks) :
    readTree (entryCode c P b i z) z.1.2.1.2 P =
      ((cutEntry c z.1 P z.2 b i).map
        (fun d => callerTree z.1.2.1 d P (pairAreaUnit P))).getD S12.emptyPrimary := by
  unfold entryCode
  cases cutEntry c z.1 P z.2 b i with
  | none => rfl
  | some d => exact callerTree_canonical hfan z.1.2.1.1 z.1.2.1.2 d P (pairAreaUnit P)

theorem chartCut_of_core (hfan : SeededFanBorel) (h : FiniteCompilerBorel) :
    I01.ChartCutBorel := by
  intro c P
  refine (h c P).2.1.prodMk (Measurable.prodMk ?_ ?_)
  · apply Measurable.of_eval
    intro b
    apply Measurable.of_eval
    intro i
    have hm := (readMode_measurable hfan).comp
      (((h c P).2.2.2 b i).1.prodMk (palmSeeds_measurable.comp measurable_fst))
    simp only [Function.comp_def,readMode_entry] at hm
    exact signedMode_measurable.comp (((h c P).2.2.2 b i).2.prodMk hm)
  · apply Measurable.of_eval
    intro b
    apply Measurable.of_eval
    intro i
    simpa only [Function.comp_def,readTree_entry hfan] using (readTree_measurable hfan P).comp
      (((h c P).2.2.2 b i).1.prodMk (palmSeeds_measurable.comp measurable_fst))

theorem blockReadout_of_core (hfan : SeededFanBorel) (h : FiniteCompilerBorel) :
    I01.BlockReadoutBorel := by
  refine ⟨referenceReadout_measurable hfan, ?_⟩
  intro c b P r hr
  convert (referenceReadout_measurable hfan c b P r hr).comp
    (((h c P).2.2.1 b).1.prodMk ((h c P).2.2.1 b).2)
    using 1
  funext z
  rfl

theorem chartMarking_of_core (h : FiniteCompilerBorel) : I01.ChartMarkingFinite :=
  chartMarking_of_realized fun c P => (h c P).1

/-- The named finite-fan statement supplies the primary coordinate of the joint map. -/
theorem finitePrimary_measurable (hf : I01.FiniteFanRealization) {P : ℝ} (hP : 0 < P) :
    Measurable (fun x : PalmSample => finitePrimary x P (pairAreaUnit P)) := by
  have : IsProbabilityMeasure (pairLaw P) := (hf P hP).2.1
  obtain ⟨z,hz⟩ := (hf P hP).2.2.exists
  exact Measurable.of_eval hz.2.1

theorem stageMarks_measurable
    {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (hp : IsMarkedPrimaryExtraction p)
    (j : ℕ) : Measurable (fun z : Ω × MosaicMarks => (p.finite j z.1,z.2)) :=
  ((hp.1.2.1 j).2.1.comp measurable_fst).prodMk measurable_snd

theorem finiteBlockAt_measurable (hr : I01.BlockReadoutBorel)
    {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (hp : IsMarkedPrimaryExtraction p)
    (F : LocalReaders) (hF : F.Borel) (c : FiniteChartCode) (b : Fin c.blocks) (j : ℕ) :
    Measurable (fun z : Ω × MosaicMarks =>
      actualBlockPair c b (p.finite j z.1) (p.scale j) z.2 (F j c b)) := by
  convert (hr.2 c b (p.scale j) (F j c b) (hF j c b)).comp
    (stageMarks_measurable p hp j) using 1
  funext z
  rfl

theorem finiteBlocksAt_measurable (hr : I01.BlockReadoutBorel)
    {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (hp : IsMarkedPrimaryExtraction p)
    (F : LocalReaders) (hF : F.Borel) (c : FiniteChartCode) (j : ℕ) :
    Measurable (fun z : Ω × MosaicMarks => fun b : Fin c.blocks =>
      actualBlockPair c b (p.finite j z.1) (p.scale j) z.2 (F j c b)) :=
  Measurable.of_eval fun b => finiteBlockAt_measurable hr p hp F hF c b j

theorem finiteCutAt_measurable (hc : I01.ChartCutBorel)
    {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (hp : IsMarkedPrimaryExtraction p)
    (c : FiniteChartCode) (j : ℕ) :
    Measurable (fun z : Ω × MosaicMarks =>
      finiteChartCut c (p.finite j z.1) (p.scale j) z.2) := by
  convert (hc c (p.scale j)).comp (stageMarks_measurable p hp j) using 1
  funext z
  rfl

theorem finitePrimaryAt_measurable (hf : I01.FiniteFanRealization)
    {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (hp : IsMarkedPrimaryExtraction p)
    (j : ℕ) : Measurable (fun z : Ω × MosaicMarks =>
      finitePrimary (p.finite j z.1) (p.scale j) (pairAreaUnit (p.scale j))) :=
  (finitePrimary_measurable hf (hp.1.2.1 j).1).comp
    ((hp.1.2.1 j).2.1.comp measurable_fst)

theorem finiteJointAt_measurable (hf : I01.FiniteFanRealization)
    (hr : I01.BlockReadoutBorel) (hc : I01.ChartCutBorel)
    {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (hp : IsMarkedPrimaryExtraction p)
    (F : LocalReaders) (hF : F.Borel) (c : FiniteChartCode) (j : ℕ) :
    Measurable (finiteJointAt p F c j) := by
  unfold finiteJointAt
  exact (finitePrimaryAt_measurable hf p hp j).prodMk
    ((finiteBlocksAt_measurable hr p hp F hF c j).prodMk (finiteCutAt_measurable hc p hp c j))

end CriticalFK.P551
