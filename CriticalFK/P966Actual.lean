import CriticalFK.P966Block
import CriticalFK.P1117Final
import CriticalFK.P656Boundary
import CriticalFK.P186Arrays

/-! P966: the base coordinates of the charts of the actual maps are tight as soon as the scaled integers, the
increment paths of the sweeps, the runs of the chunks and the detached perimeters are. The modes stay in a fixed compact set. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P966
open I01

theorem stepPath_const (δ : ℝ≥0) (y : EuclideanSpace ℝ (Fin 2)) (u : ℕ → EuclideanSpace ℝ (Fin 2)) (hu : ∀ k, u k = y) :
    GMCTilings.stepPath δ u = ⟨fun _ => y, IsCadlag.const⟩ := by
  obtain rfl : u = fun _ => y := funext hu
  unfold GMCTilings.stepPath
  split_ifs
  · rfl
  · rfl

/-- The path of a list of runs, on the scale `P`. -/
def runPath (P : ℝ) (runs : List ℕ) : S12.SidePath :=
  GMCTilings.stepPath (Real.toNNReal (1 / P)) fun k =>
    WithLp.toLp 2 ![(min k runs.length : ℝ) / P, ((runs.take k).sum : ℝ) / P]

theorem runPath_nil (P : ℝ) : runPath P [] = ⟨fun _ => WithLp.toLp 2 ![0, 0], IsCadlag.const⟩ :=
  stepPath_const _ _ _ fun k => by simp

theorem stepWordPath_nil (P : ℝ) : stepWordPath P [] = ⟨fun _ => WithLp.toLp 2 ![0, 0], IsCadlag.const⟩ :=
  stepPath_const _ _ _ fun k => by simp

variable {c : FiniteChartCode} {b : Fin c.blocks}

theorem blockRunPath_eq (a : BlockAtom c b) (P : ℝ) (s : ℕ) : blockRunPath a P s =
    runPath P (if h : s < (compiledLayout c b).chunks.length then a.1.1.2.2 ⟨s, h⟩ else []) := rfl

theorem blockSweepPath_eq (a : BlockAtom c b) (P : ℝ) (s : ℕ) : blockSweepPath a P s =
    stepWordPath P (if h : s < (compiledLayout c b).sweeps.length then
      List.ofFn (fun k : Fin (a.1.1.1.1 ⟨s, h⟩) => (a.1.1.1.2 ⟨s, h⟩ k).1) else []) := rfl

/-! ### The modes -/

def modeSet : Set EntryMode := univ ×ˢ univ ×ˢ
  (univ.pi fun _ => insert (.inl ()) (Sum.inr '' Icc (0 : ℝ) 1)) ×ˢ
  (univ.pi fun _ => insert (.inl ()) (Sum.inr '' ({0, 1} : Set ℕ)))

theorem modeSet_compact : IsCompact modeSet :=
  isCompact_univ.prod (isCompact_univ.prod
    ((isCompact_univ_pi fun _ => (isCompact_Icc.image continuous_inr).insert _).prod
      (isCompact_univ_pi fun _ => ((Set.toFinite _).isCompact.image continuous_inr).insert _)))

theorem freshMode_mem : freshMode ∈ modeSet :=
  ⟨mem_univ _, mem_univ _, fun _ _ => .inl rfl, fun _ _ => .inl rfl⟩

theorem signedMode_mem {s : Option (Bool × Bool)} {e : EntryMode} (h : e ∈ modeSet) : signedMode s e ∈ modeSet :=
  ⟨mem_univ _, mem_univ _, h.2.2⟩

theorem callerMode_mem {k : ℕ} (x : FiniteSample k) (d : FanCaller (ST1.representative x.1.1)) :
    callerMode x d ∈ modeSet := by
  unfold callerMode
  split_ifs
  · exact ⟨mem_univ _, mem_univ _, freshMode_mem.2.2⟩
  refine ⟨mem_univ _, mem_univ _, fun i _ => ?_, fun i _ => ?_⟩
  · change (match d.targetAt x i with
      | none => (.inl () : Unit ⊕ ℝ)
      | some slot => .inr ((d.disk.boundary.idxOf slot : ℝ) / d.disk.filling.1)) ∈ _
    rcases d.targetAt x i with _ | t
    · exact .inl rfl
    · refine .inr ⟨_, ⟨by positivity, div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)⟩, rfl⟩
      rw [← P656.boundary_length d.disk]
      exact_mod_cast List.idxOf_le_length
  · change (match d.targetAt x i.unpair.1, d.targetAt x i.unpair.2 with
      | some s, some t => (.inr (if d.disk.boundary.idxOf s ≤ d.disk.boundary.idxOf t then 0 else 1) : Unit ⊕ ℕ)
      | _, _ => .inl ()) ∈ _
    rcases d.targetAt x i.unpair.1 with _ | s
    · exact .inl rfl
    rcases d.targetAt x i.unpair.2 with _ | t
    · exact .inl rfl
    · refine .inr ⟨_, ?_, rfl⟩
      split_ifs <;> simp

theorem cutMode_mem (x : PalmSample) (P : ℝ) (m : MosaicMarks) (o i) : (finiteChartCut c x P m).2.1 o i ∈ modeSet := by
  refine signedMode_mem ?_
  rcases cutEntry c x P m o i with _ | d
  · exact freshMode_mem
  · exact callerMode_mem _ _

/-! ### The coordinates which have to be controlled -/

variable {X : Type} [MeasurableSpace X] {μ : ℕ → Measure X}

/-- The number of outer sides of chunk number `i`. -/
def chunkOuter (x : PalmSample) (P : ℝ) (h : ℕ) (m : MosaicMarks) (i : ℕ) : ℕ :=
  ((pieceWithChunk (finiteMosaicPieces x P h m) i).map (·.outerCount)).getD 0

/-- The degree of the terminal disk of piece number `i`. -/
def pieceDegree (x : PalmSample) (P : ℝ) (h : ℕ) (m : MosaicMarks) (i : ℕ) : ℕ :=
  (((finiteMosaicPieces x P h m)[i]?).bind (·.terminalDisk)).getD ⟨0, S03.pointDisk⟩ |>.1

structure ActualOT (c : FiniteChartCode) (μ : ℕ → Measure X) (x : ℕ → X → PalmSample) (m : X → MosaicMarks)
    (P : ℕ → ℝ) : Prop where
  coord : ∀ i, OT μ fun j z => ((chartCoordinates c.key (x j z) (P j) (m z)).Y i : ℝ) / P j
  disc : ∀ i, OT μ fun j z => ((chartCoordinates c.key (x j z) (P j) (m z)).e i : ℝ) / P j
  elapsed : ∀ i, OT μ fun j z => ((chartCoordinates c.key (x j z) (P j) (m z)).elapsed i : ℝ) / F05.peelingTime (P j)
  time : ∀ i, OT μ fun j z => ((actualSweep (x j z) (P j) c.key.requests (m z) i).length : ℝ) / F05.peelingTime (P j)
  sweep : ∀ i, OT μ fun j z => stepWordPath (P j) ((actualSweep (x j z) (P j) c.key.requests (m z) i).map Prod.fst)
  outer : ∀ b (i : Fin (compiledLayout c b).chunks.length),
    OT μ fun j z => (chunkOuter (x j z) (P j) c.key.requests (m z) (compiledLayout c b).chunks[i].val : ℝ) / P j
  run : ∀ b (i : Fin (compiledLayout c b).chunks.length),
    OT μ fun j z => runPath (P j) (actualChunkRuns (x j z) (P j) c.key.requests (m z) (compiledLayout c b).chunks[i].val)
  child : ∀ b (i : Fin (compiledLayout c b).sweeps.length), ∀ ε : ℝ≥0∞, 0 < ε → ∃ C : ℝ, ∀ j,
    μ j {z | ∃ e ∈ actualSweep (x j z) (P j) c.key.requests (m z) (compiledLayout c b).sweeps[i], C < |(e.2.2.1 : ℝ) / P j|} ≤ ε
  terminal : ∀ b (i : Fin (compiledLayout c b).terminals.length),
    OT μ fun j z => (pieceDegree (x j z) (P j) c.key.requests (m z) (compiledLayout c b).terminals[i] : ℝ) / P j

variable {x : ℕ → X → PalmSample} {m : X → MosaicMarks} {P : ℕ → ℝ}

/-- Affine expressions in tight coordinates are tight. -/
theorem ActualOT.eval (hP' : Tendsto P atTop atTop) (H : ActualOT c μ x m P)
    (e : S12.SlotExpression c.key.schema.first.length c.key.schema.chunks) :
    OT μ fun j z => ((e.eval (chartCoordinates c.key (x j z) (P j) (m z)).Y
      (chartCoordinates c.key (x j z) (P j) (m z)).e : ℤ) : ℝ) / P j := by
  induction e with
  | first i => exact H.coord i
  | discrepancy i => exact H.disc i
  | unit n =>
    obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _
      ((tendsto_const_nhds (x := (n : ℝ))).div_atTop hP')).exists_norm_le
    exact .of_compact (Icc (-C) C) isCompact_Icc fun j z => abs_le.1 (hC _ ⟨j, rfl⟩)
  | add a b ha hb =>
    have := (ha.prod hb).comp (g := fun y : ℝ × ℝ => y.1 + y.2) (by fun_prop)
    simpa [S12.SlotExpression.eval, add_div] using this
  | neg a ha =>
    have := ha.comp (g := fun y : ℝ => -y) (by fun_prop)
    simpa [S12.SlotExpression.eval, neg_div] using this

theorem ActualOT.block (hP' : Tendsto P atTop atTop) (H : ActualOT c μ x m P) (b : Fin c.blocks) :
    BlockOT μ (fun j z => actualBlockAtom c b (x j z) (P j) (m z)) P where
  rows i := H.eval hP' ((compiledProgram c).row b i)
  time i := H.time _
  outer i := H.outer b i
  sweep s := by
    simp only [blockSweepPath_eq]
    by_cases hs : s < (compiledLayout c b).sweeps.length
    · simp only [hs, dite_true]
      convert H.sweep (compiledLayout c b).sweeps[s] using 5 with j z
      exact List.ofFn_getElem_eq_map _ _
    · simp only [hs, dite_false, stepWordPath_nil]
      exact .const _
  run s := by
    simp only [blockRunPath_eq]
    by_cases hs : s < (compiledLayout c b).chunks.length
    · simp only [hs, dite_true]
      exact H.run b ⟨s, hs⟩
    · simp only [hs, dite_false, runPath_nil]
      exact .const _
  child i ε hε := by
    obtain ⟨C, hC⟩ := H.child b i ε hε
    refine ⟨C, fun j => (measure_mono fun z hz => ?_).trans (hC j)⟩
    obtain ⟨k, hk⟩ := hz
    exact ⟨_, List.getElem_mem k.2, hk⟩
  terminal i := H.terminal b i

section space
attribute [local instance] P186.borelSum

instance scalesT2 : T2Space ChartScales := inferInstance
instance scalesBorel : BorelSpace ChartScales := inferInstance
instance scalesCountable : SecondCountableTopology ChartScales := inferInstance
local instance : SecondCountableTopology (ℕ → Unit ⊕ ℝ) := inferInstance
local instance : SecondCountableTopology (ℕ → Unit ⊕ ℕ) := inferInstance
local instance : BorelSpace (ℕ → Unit ⊕ ℝ) := inferInstance
local instance : BorelSpace (ℕ → Unit ⊕ ℕ) := inferInstance
instance modeT2 : T2Space EntryMode := inferInstance
instance modeCountable : SecondCountableTopology EntryMode := inferInstance
instance modeBorel : BorelSpace EntryMode := by
  unfold entryModeTopology entryModeMeasurable
  infer_instance
instance referenceT2 : T2Space P551.ReferenceBase := inferInstance
instance referenceCountable : SecondCountableTopology P551.ReferenceBase := inferInstance
instance referenceBorel : BorelSpace P551.ReferenceBase := inferInstance
instance actualT2 (c : FiniteChartCode) : T2Space (P551.ActualBase c) := inferInstance
instance actualBorel (c : FiniteChartCode) : BorelSpace (P551.ActualBase c) := inferInstance
end space

/-- The actual half, from the chart coordinates. -/
theorem actualTight_of (H : ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω), IsMarkedPrimaryExtraction p →
    ∀ c bound, ActualOT c (fun j => finiteChartMeasure p c bound j) (fun j z => p.finite j z.1) (fun z => z.2) p.scale) :
    P551.ActualBaseTight := by
  intro Ω _ p F _ hp c bound
  have h := H Ω p hp c bound
  refine OT.tight_map ?_ (.prod (.pi fun b => (h.block hp.1.1 b).base _) (.prod (.prod (.pi fun i => ?_) (.prod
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

end CriticalFK.P966
