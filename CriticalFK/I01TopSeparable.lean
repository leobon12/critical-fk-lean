import CriticalFK.I01TopProjections
import CriticalFK.I01DefsTreeCharts
import CriticalFK.I01DefsLocalCases

/-! Lemma 7.11 gives the hypothesis `c.Separable` of all statements 7.15 to 7.27: every
chart code which some family of separated buffers retains with positive mass is
separable. So the restriction to separable codes loses no chart. -/
noncomputable section
open Set MeasureTheory
open scoped Classical
namespace CriticalFK.I01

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

/-- The groups of a retained chart are filtered ranges, so no piece stands twice in one. -/
theorem groups_nodup {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) {B : ℕ}
    (buffers : S12.PrivateBuffers B ST1.Sphere) {c : FiniteChartCode} {z : Ω × MosaicMarks}
    (hz : RetainedChart p buffers c z) : ∀ g ∈ c.groups, g.Nodup := by
  obtain ⟨j, -, -, hj⟩ := hz.2.2.exists
  rw [← hj]
  intro g hg
  obtain ⟨a, -, rfl⟩ := List.mem_map.mp hg
  exact List.nodup_range.filter _

theorem separable_index (h₁ : U7_11a) (h₂ : U7_11a_first) (h₃ : U7_11b) {Ω : Type}
    [MeasurableSpace Ω] (p : PrimaryData Ω) {B : ℕ} (b : S12.PrivateBuffers B ST1.Sphere)
    (hb : b.Separated) (hp : IsMarkedPrimaryExtraction p) (h : ℕ)
    (hc : compiledChartLaw p b h ≠ 0) : (chartIndex h).1.Separable := by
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
  exact ⟨hcomp, hz₁, ⟨⟨hz₂, groups_nodup p b hw.2⟩, terminals_once p b hx hw.2⟩, fun b a ha => (hz₃ b a).1 ha⟩

/-- L7.11 for one code and one bound of the marks. -/
theorem separable_of (h₁ : U7_11a) (h₂ : U7_11a_first) (h₃ : U7_11b) {Ω : Type}
    [MeasurableSpace Ω] (p : PrimaryData Ω) {B : ℕ} (b : S12.PrivateBuffers B ST1.Sphere)
    (hb : b.Separated) (hp : IsMarkedPrimaryExtraction p) (c : FiniteChartCode) (bound : ℕ)
    (hc : compiledChartLaw p b (Encodable.encode (c,bound)) ≠ 0) : c.Separable := by
  have := separable_index h₁ h₂ h₃ p b hb hp _ hc
  rwa [show chartIndex (Encodable.encode (c,bound)) = (c,bound) by simp [chartIndex]] at this

#print axioms separable_of

end CriticalFK.I01
