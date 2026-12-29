import CriticalFK.I01DefsLocalCases
import CriticalFK.I01StatementsBlockExtraction
import CriticalFK.S12

/-! Statements 7.9 to 7.12 on the actual chart library of a common extraction.
The atoms and weighted slots of the paper's proof are asked for by existence;
everything later uses only the lattice of `compiledProgram`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.I01

/-- The kinds which a block has to record: sizes and changes of its retained
pieces, terminal sizes, and every branch between two of its interfaces. -/
def requiredKinds (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks)
    (b : Fin c.blocks) : Set S12.LocalRowKind :=
  let group := c.groups[b.val]?.getD []
  {k | (∃ i ∈ group, ∃ q ∈ pieceRows c.key.requests i, k = q.kind) ∨
    ∃ q ∈ transportRows x P c.key.requests m group, k = q.kind}

/-- D7.10, p.116. from: Realized (definition of the chart code); D7_7, P7_9. -/
def D7_10 : Prop := ∀ (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks),
  c.Realized x P m → S12.D7_10 (compiledProgram c) (requiredKinds c x P m)

/-- U7.9a, pp.115--116. from: D7_7, U7_6a, P5_3, P5_16, L7_6,
HasMosaicLimits, U7_8a_actual, FiniteChartCompilation. -/
def U7_9a : Prop := ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω) (F : LocalReaders)
  (L : BlockLimits Ω) B (buffers : S12.PrivateBuffers B ST1.Sphere), buffers.Separated →
  IsBlockExtraction p F L →
    ∀ c bound, S12.U7_9a (chartReadouts p L buffers c bound)

/-- P7.9 readouts, pp.114--116. from: L7_6, U7_6a, U7_8a_actual, U7_9a, U7_9b. -/
def P7_9_readouts : Prop := ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω)
  (F : LocalReaders) (L : BlockLimits Ω) B (buffers : S12.PrivateBuffers B ST1.Sphere),
    buffers.Separated → IsBlockExtraction p F L → ∀ c bound, S12.P7_9_readouts (chartReadouts p L buffers c bound)

/-- P7.9, pp.114--116. from: P7_9_readouts, U7_9a. -/
def P7_9 : Prop := ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω) (F : LocalReaders)
  (L : BlockLimits Ω) B (buffers : S12.PrivateBuffers B ST1.Sphere), buffers.Separated →
  IsBlockExtraction p F L →
    ∀ c bound, S12.P7_9 (chartReadouts p L buffers c bound)

/-- E7.1 semantic, p.116. from: compiledProgram_exact (proved below). -/
def E7_1_semantic : Prop := ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω)
  (L : BlockLimits Ω) B (buffers : S12.PrivateBuffers B ST1.Sphere) c bound,
    S12.E7_1_semantic (chartReadouts p L buffers c bound)

/-- E7.1 with matrices, p.116. from: E7_1_semantic (proved below). -/
def E7_1_matrix : Prop := ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω)
  (L : BlockLimits Ω) B (buffers : S12.PrivateBuffers B ST1.Sphere) c bound,
    S12.E7_1_actual (chartReadouts p L buffers c bound)

/-- U7.11a, pp.116--117. from: D7_7, E7_1_actual, U7_9a, P5_3, L5_10,
X-CauchyRecords, X-LevyCounting, X-LevyReversal, HasMosaicLimits. -/
def U7_11a : Prop := ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω)
  B (buffers : S12.PrivateBuffers B ST1.Sphere), buffers.Separated → IsMarkedPrimaryExtraction p →
    ∃ A : ChartAtoms Ω, S12.U7_11a (chartProjections p buffers A)

/-- U7.11a, free retained rows, p.118. from: compiledRow_unique, D7_7.
On an independent chart the row of a retained coordinate IS this coordinate. -/
def U7_11a_first : Prop := ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω)
  B (buffers : S12.PrivateBuffers B ST1.Sphere) (A : ChartAtoms Ω), buffers.Separated →
    IsMarkedPrimaryExtraction p → S12.U7_11a_first (chartProjections p buffers A)

/-- U7.11b, p.118. from: E7_1_actual, U7_11a. -/
def U7_11b : Prop := ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω)
  B (buffers : S12.PrivateBuffers B ST1.Sphere) (A : ChartAtoms Ω), buffers.Separated →
    IsMarkedPrimaryExtraction p → S12.U7_11b (chartProjections p buffers A)

/-- L7.11 splitting, pp.116--118. from: U7_11a (proved below). -/
def L7_11_split : Prop := ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω)
  B (buffers : S12.PrivateBuffers B ST1.Sphere) (A : ChartAtoms Ω), buffers.Separated →
    IsMarkedPrimaryExtraction p → S12.L7_11_split (chartProjections p buffers A)

/-- L7.11 columns, p.118. from: U7_11a, U7_11b, F07.simultaneous_column_reduction. -/
def L7_11_columns : Prop := ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω)
  B (buffers : S12.PrivateBuffers B ST1.Sphere) (A : ChartAtoms Ω), buffers.Separated →
    IsMarkedPrimaryExtraction p → S12.L7_11_columns (chartProjections p buffers A)

/-- L7.11 fibers, p.118. from: U7_11a_first, L7_11_split, U7_11b,
F07.fixed_coordinate_fibers, F07.free_retained_coordinates. -/
def L7_11_fibers : Prop := ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω)
  B (buffers : S12.PrivateBuffers B ST1.Sphere) (A : ChartAtoms Ω), buffers.Separated →
    IsMarkedPrimaryExtraction p → S12.L7_11_fibers (chartProjections p buffers A)

/-- L7.11, pp.116--118. from: L7_11_split, L7_11_columns, L7_11_fibers. -/
def L7_11 : Prop := ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω)
  B (buffers : S12.PrivateBuffers B ST1.Sphere) (A : ChartAtoms Ω), buffers.Separated →
    IsMarkedPrimaryExtraction p → S12.L7_11 (chartProjections p buffers A)

/-- U7.12a, pp.118--119. from: D7_7, E7_1_actual, U7_9a, U7_9b. -/
def U7_12a : Prop := ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω)
  B (buffers : S12.PrivateBuffers B ST1.Sphere), buffers.Separated → IsMarkedPrimaryExtraction p →
    ∃ A : ChartAtoms Ω, S12.U7_12a (chartProjections p buffers A)

/-- L7.12 bounded data, pp.118--119. from: U7_11a, U7_11b, U7_12a,
F07.local_type_of_counting. -/
def L7_12_bounded : Prop := ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω)
  B (buffers : S12.PrivateBuffers B ST1.Sphere) (A : ChartAtoms Ω), buffers.Separated →
    IsMarkedPrimaryExtraction p → S12.L7_12_bounded (chartProjections p buffers A)

/-- L7.12, pp.118--119. from: L7_12_bounded, U7_12b (proved below). -/
def L7_12 : Prop := ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω)
  B (buffers : S12.PrivateBuffers B ST1.Sphere) (A : ChartAtoms Ω), buffers.Separated →
    IsMarkedPrimaryExtraction p → S12.L7_12 (chartProjections p buffers A)

theorem D7_10_of : D7_10 := by
  intro c x P m hx b kind hk
  have hrow : c.rows[b] = ((c.groups[b.val]?.getD []).flatMap (pieceRows c.key.requests) ++
      transportRows x P c.key.requests m (c.groups[b.val]?.getD [])).dedup := by
    have hrows : c.rows = c.groups.map fun g =>
        (g.flatMap (pieceRows c.key.requests) ++ transportRows x P c.key.requests m g).dedup := by
      conv_lhs => rw [← hx.2]
      rfl
    have hb : b.val < c.groups.length := by
      have h := b.isLt
      have h' : c.blocks = c.groups.length := by
        change c.rows.length = _
        rw [hrows, List.length_map]
      omega
    have : c.rows[b] = (c.groups.map fun g => (g.flatMap (pieceRows c.key.requests) ++
        transportRows x P c.key.requests m g).dedup)[b.val]'(by simpa using hb) := by
      simp only [Fin.getElem_fin]; congr 1
    rw [this, List.getElem_map, List.getElem?_eq_getElem hb]; rfl
  have key : ∀ q ∈ c.rows[b], ∃ i, (compiledProgram c).kind b i = q.kind := by
    intro q hq
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hq
    exact ⟨⟨i,hi⟩, rfl⟩
  rcases hk with ⟨i, hi, q, hq, rfl⟩ | ⟨q, hq, rfl⟩
  · exact key q (by rw [hrow]; exact List.mem_dedup.2 (List.mem_append.2
      (.inl (List.mem_flatMap.2 ⟨i, hi, hq⟩))))
  · exact key q (by rw [hrow]; exact List.mem_dedup.2 (List.mem_append.2 (.inr hq)))

theorem E7_1_semantic_of : E7_1_semantic := by
  intro Ω _ p L B buffers c bound
  change ∀ᵐ z ∂compiledChartLaw p buffers (Encodable.encode (c,bound)), _
  have hi : chartIndex (Encodable.encode (c,bound)) = (c,bound) := by simp [chartIndex]
  by_cases hc : c.Compilable
  · refine .of_forall fun z r hr => ?_
    funext b i
    change (slotRowValue c.key r.sample r.scale r.marks c.rows[b][i]).getD 0 = _
    rw [compiledProgram_exact c hc r.sample r.scale r.marks hr b i]
    rfl
  · rw [compiledChartLaw, hi, ite_eq_right hc]
    simp

theorem E7_1_matrix_of : E7_1_matrix := fun Ω _ p L B buffers c bound =>
  S12.E7_1_actual_of _ (E7_1_semantic_of Ω p L B buffers c bound)

theorem P7_9_of (h : P7_9_readouts) (h' : U7_9a) : P7_9 :=
  fun Ω _ p F L B b hb hp c n => ⟨h Ω p F L B b hb hp c n, h' Ω p F L B b hb hp c n⟩

/-- The splitting does not mention the atoms, so it holds for every record. -/
theorem L7_11_split_of (h : U7_11a) : L7_11_split := by
  intro Ω _ p B b A hb hp
  obtain ⟨A', hA⟩ := h Ω p B b hb hp
  exact fun h => S12.L7_11_split_of (chartProjections p b A') hA h

theorem L7_11_of (h : L7_11_split) (h' : L7_11_columns) (h'' : L7_11_fibers) : L7_11 :=
  fun Ω _ p B b A hb hp => ⟨h Ω p B b A hb hp, h' Ω p B b A hb hp, h'' Ω p B b A hb hp⟩

theorem L7_12_of (h : L7_12_bounded) : L7_12 :=
  fun Ω _ p B b A hb hp => S12.L7_12_of _ (h Ω p B b A hb hp) S12.U7_12b_proved

end CriticalFK.I01
