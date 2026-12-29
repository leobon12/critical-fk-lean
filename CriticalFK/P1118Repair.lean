import CriticalFK.I01TopProjections
import CriticalFK.I01DefsTreeCharts
import CriticalFK.I01DefsLocalCases

/-! P1118: tested text of the repair of `I01.FiniteChartCode.Separable`, from `I01` modules only. -/
noncomputable section
open Set MeasureTheory
open scoped Classical
namespace CriticalFK.P1118
open I01

/-- `Separable` with one more clause: no terminal is retained by two blocks (and, since K19, no piece stands twice in a group). The clause stands
next to the one about the first coordinates, so that `hc.2.2.2` keeps its meaning. -/
def SeparableNew (c : FiniteChartCode) : Prop :=
  c.Compilable ∧ F07.SplitImage (compiledProgram c).compile.M ∧
  (((∀ b (z : F07.IntVec (firstPositions c b).length), ∃ y : F07.IntVec c.key.schema.first.length,
    (LinearMap.funLeft ℤ ℤ (fun i => (firstPositions c b)[i]))
      ((compiledProgram c).compile.M y b) = z) ∧ ∀ g ∈ c.groups, g.Nodup) ∧
   ∀ (b b' : Fin c.blocks) (i : ℕ), SlotRowQuery.terminal i ∈ c.rows[b] →
    SlotRowQuery.terminal i ∈ c.rows[b'] → b = b') ∧
  ∀ b a, a ∉ c.localChunks b →
    (compiledProgram c).compile.column a b ∈ (compiledProgram c).compile.lattice b

/-- A terminal row of a realized code comes from the group of its block. -/
theorem terminal_row_group {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks}
    (hx : c.Realized x P m) {b : Fin c.blocks} {i : ℕ}
    (h : SlotRowQuery.terminal i ∈ c.rows[b]) : ∃ g, c.groups[b.val]? = some g ∧ i ∈ g := by
  have hs : c.rows = c.groups.map fun g =>
      (g.flatMap (pieceRows c.key.requests) ++ transportRows x P c.key.requests m g).dedup := by
    conv_lhs => rw [← hx.2]
    rfl
  have hb : c.rows[b.val]? = some c.rows[b] := List.getElem?_eq_getElem b.isLt
  have hb' := (congrArg (fun rows => rows[b.val]?) hs).symm.trans hb
  rw [List.getElem?_map] at hb'
  obtain ⟨g, hg, he⟩ := Option.map_eq_some_iff.mp hb'
  refine ⟨g, hg, ?_⟩
  rw [← he, List.mem_dedup, List.mem_append] at h
  rcases h with h | h
  · obtain ⟨j, hj, h⟩ := List.mem_flatMap.mp h
    unfold pieceRows at h
    split at h
    · simp only [List.mem_append] at h
      rcases h with (h | h) | h <;> split_ifs at h <;> simp at h
      rwa [h]
    · simp at h
  · obtain ⟨a, _, h⟩ := List.mem_flatMap.mp h
    obtain ⟨b, _, h⟩ := List.mem_flatMap.mp h
    obtain ⟨r, _, h⟩ := List.mem_flatMap.mp h
    simp at h

theorem terminals_once {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) {B : ℕ}
    (buffers : S12.PrivateBuffers B ST1.Sphere) {c : FiniteChartCode} {z : Ω × MosaicMarks}
    (hx : ∃ x P m, c.Realized x P m) (hz : RetainedChart p buffers c z)
    (b b' : Fin c.blocks) (i : ℕ) (h : SlotRowQuery.terminal i ∈ c.rows[b])
    (h' : SlotRowQuery.terminal i ∈ c.rows[b']) : b = b' := by
  obtain ⟨x, P, m, hx⟩ := hx
  obtain ⟨j, -, -, hj⟩ := hz.2.2.exists
  have key : ∀ b : Fin c.blocks, SlotRowQuery.terminal i ∈ c.rows[b] → ∃ a : Fin B, a.val = b.val ∧
      (finiteRetention p buffers j z.1 c.key.requests z.2).assignment i = some a := by
    intro b h
    obtain ⟨g, hg, hi⟩ := terminal_row_group hx h
    rw [← hj] at hg
    unfold retentionGroups at hg
    rw [List.getElem?_map] at hg
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hg
    obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.mp ha
    refine ⟨a, ?_, by simpa using (List.mem_filter.mp hi).2⟩
    rw [← h2]
    simp
  obtain ⟨a, ha, h1⟩ := key b h
  obtain ⟨a', ha', h2⟩ := key b' h'
  obtain rfl : a = a' := Option.some.inj (h1.symm.trans h2)
  exact Fin.ext (ha.symm.trans ha')

theorem separable_index_new (h₁ : U7_11a) (h₂ : U7_11a_first) (h₃ : U7_11b) {Ω : Type}
    [MeasurableSpace Ω] (p : PrimaryData Ω) {B : ℕ} (b : S12.PrivateBuffers B ST1.Sphere)
    (hb : b.Separated) (hp : IsMarkedPrimaryExtraction p) (h : ℕ)
    (hc : compiledChartLaw p b h ≠ 0) : SeparableNew (chartIndex h).1 := by
  have hcomp : (chartIndex h).1.Compilable := by
    by_contra hn
    exact hc (ite_eq_right hn)
  have hs := L7_11_split_of h₁ Ω p B b (noAtoms Ω) hb hp h
  have hf := h₂ Ω p B b (noAtoms Ω) hb hp h
  obtain ⟨_, hu⟩ := h₃ Ω p B b (noAtoms Ω) hb hp
  have : (ae ((chartProjections p b (noAtoms Ω)).law h)).NeBot := ae_neBot.2 hc
  obtain ⟨z, ⟨hz₁, hz₂⟩, hz₃⟩ := ((hs.and hf).and (hu h)).exists
  have hx : ∃ x P m, (chartIndex h).1.Realized x P m := by
    by_contra hn
    have he := hcomp.1 (.unit 0) (.unit 1) fun x P m hx => (hn ⟨x, P, m, hx⟩).elim
    have := congrArg S12.IntegerRow.constant he
    norm_num [S12.SlotExpression.compile] at this
  have hr : {z | (chartIndex h).1.Absorbs ∧ RetainedChart p b (chartIndex h).1 z}.Nonempty := by
    by_contra hn
    rw [compiledChartLaw_of p b h hcomp, Set.not_nonempty_iff_eq_empty.mp hn,
      Measure.restrict_empty] at hc
    exact hc rfl
  obtain ⟨w, hw⟩ := hr
  exact ⟨hcomp, hz₁, ⟨⟨hz₂, fun g hg => by
    obtain ⟨j, -, -, hj⟩ := hw.2.2.2.exists
    rw [← hj] at hg
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hg
    exact List.nodup_range.filter _⟩, terminals_once p b hx hw.2⟩, fun b a ha => (hz₃ b a).1 ha⟩

#print axioms separable_index_new
end CriticalFK.P1118
