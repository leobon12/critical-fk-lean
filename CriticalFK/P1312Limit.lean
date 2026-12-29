import CriticalFK.P538Stars
import CriticalFK.P552Cases
import CriticalFK.P552Plan

/-! P1312: upper limits of the pieces, and the bookkeeping of the groups of a chart. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical
namespace CriticalFK.P1312
open I01

theorem upper_mono {A B : ℕ → Set ST1.Sphere} (h : ∀ᶠ j in atTop, A j ⊆ B j) :
    spatialUpperLimit A ⊆ spatialUpperLimit B := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  intro y hy
  refine mem_iInter.mpr fun k => ?_
  refine closure_mono (iUnion₂_subset fun j hj => ?_) (mem_iInter.mp hy (max N k))
  exact (hN j ((le_max_left _ _).trans hj)).trans
    (subset_iUnion₂_of_subset j ((le_max_right _ _).trans hj) subset_rfl)

/-- Sets which meet a compact set from some size on meet it in the limit. -/
theorem upper_meets {A : ℕ → Set ST1.Sphere} {K : Set ST1.Sphere} (hK : IsCompact K)
    (h : ∀ᶠ j in atTop, (A j ∩ K).Nonempty) : (spatialUpperLimit A ∩ K).Nonempty := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  choose y hy using fun n => hN (N + n) (Nat.le_add_right _ _)
  obtain ⟨z, hz, r, hr, hlim⟩ := hK.tendsto_subseq fun n => (hy n).2
  refine ⟨z, mem_iInter.mpr fun k => ?_, hz⟩
  apply isClosed_closure.mem_of_tendsto hlim
  filter_upwards [hr.tendsto_atTop.eventually (eventually_ge_atTop k)] with n hn
  exact subset_closure (mem_iUnion₂.mpr ⟨N + r n, by omega, (hy (r n)).1⟩)

theorem assignment_meets {B : ℕ} {b : S12.PrivateBuffers B ST1.Sphere} {K : Set ST1.Sphere}
    {a : Fin B} (h : patchAssignment b K = some a) : (K ∩ b.protection a).Nonempty := by
  unfold patchAssignment at h
  have h1 := List.find?_some h
  exact of_decide_eq_true h1

/-- Both ports of a transport row belong to pieces of the group. -/
theorem transport_group {x : PalmSample} {P : ℝ} {h : ℕ} {m : MosaicMarks} {g : List ℕ}
    {s t : BoundaryPort} {rev : Bool} {k : ℕ}
    (hq : SlotRowQuery.transport s t rev k ∈ transportRows x P h m g) : s.1 ∈ g ∧ t.1 ∈ g := by
  have port : ∀ {o : Bool} {s : BoundaryPort}, s ∈ g.flatMap (piecePorts · o) → s.1 ∈ g := by
    intro o s hs
    obtain ⟨i, hi, hs⟩ := List.mem_flatMap.mp hs
    simp only [piecePorts, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> exact hi
  obtain ⟨a, ha, hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨b, hb, hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨j, hj, hq⟩ := List.mem_flatMap.mp hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with hq | hq
  · cases hq
    exact ⟨port ha, port hb⟩
  · contradiction

theorem realized_group {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks}
    (hx : c.Realized x P m) (b : Fin c.blocks) {s t : BoundaryPort} {rev : Bool} {k : ℕ}
    (hq : SlotRowQuery.transport s t rev k ∈ c.rows[b]) :
    ∃ g, c.groups[b.val]? = some g ∧ s.1 ∈ g ∧ t.1 ∈ g := by
  have hr := P552.realized_rows c x P m hx
  have h1 : c.rows[b.val]? = some c.rows[b] := List.getElem?_eq_getElem b.isLt
  have h2 := (congrArg (fun l => l[b.val]?) hr).symm.trans h1
  rw [List.getElem?_map] at h2
  obtain ⟨g, hg, he⟩ := Option.map_eq_some_iff.mp h2
  refine ⟨g, hg, ?_⟩
  rw [← he, List.mem_dedup, List.mem_append] at hq
  rcases hq with hq | hq
  · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hq
    exact absurd hi (P552.pieceRows_not_transport _ _ _ _ _ _)
  · exact transport_group hq

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {B : ℕ}
  {buffers : S12.PrivateBuffers B ST1.Sphere} {c : FiniteChartCode} {z : Ω × MosaicMarks}

theorem group_assignment {j : ℕ} {b : ℕ} {g : List ℕ} {i : ℕ} (hb : b < B)
    (hg : (retentionGroups p buffers j z.1 c.key.requests z.2)[b]? = some g) (hi : i ∈ g) :
    (finiteRetention p buffers j z.1 c.key.requests z.2).assignment i = some ⟨b, hb⟩ := by
  unfold retentionGroups at hg
  rw [List.getElem?_map] at hg
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hg
  have h2 := of_decide_eq_true (List.mem_filter.mp hi).2
  rw [h2]
  obtain ⟨h3, h4⟩ := List.getElem?_eq_some_iff.mp ha
  rw [← h4]; simp

theorem blocks_eq {x : PalmSample} {P : ℝ} {m : MosaicMarks} (hx : c.Realized x P m) {j : ℕ}
    (hg : retentionGroups p buffers j z.1 c.key.requests z.2 = c.groups) : c.blocks = B := by
  have hr := congrArg List.length (P552.realized_rows c x P m hx)
  change c.rows.length = B
  rw [hr, List.length_map, ← hg]
  simp [retentionGroups]

/-- The limit star of a piece of a group lies in the buffer of this group. -/
theorem star_buffer (hb : buffers.Separated) (hz : RetainedChart p buffers c z)
    (hc : ∀ᶠ j in atTop, c.Realized (p.finite j z.1) (p.scale j) z.2)
    (b : Fin c.blocks) {g : List ℕ} (hg : c.groups[b.val]? = some g) {i : ℕ} (hi : i ∈ g) :
    spatialUpperLimit (fun j => retainedStar p j z.1 c.key.requests z.2 i) ⊆
      (chartBuffers buffers c).buffer b := by
  obtain ⟨j0, hj0, hr0⟩ := (hz.2.2.and hc).exists
  have hB : c.blocks = B := blocks_eq hr0 hj0.2.2
  have hbB : b.val < B := hB ▸ b.isLt
  have hbuf : (chartBuffers buffers c).buffer b = buffers.buffer ⟨b.val, hbB⟩ := by
    unfold chartBuffers
    rw [dite_eq_left hB]
    rfl
  rw [hbuf]
  have hmeet : ∀ᶠ j in atTop, (retainedStar p j z.1 c.key.requests z.2 i ∩
      buffers.protection ⟨b.val, hbB⟩).Nonempty := by
    filter_upwards [hz.2.2] with j hj
    obtain ⟨y, hy, hy'⟩ := assignment_meets
      (group_assignment (p := p) (buffers := buffers) (c := c) (z := z) hbB (hj.2.2 ▸ hg) hi)
    refine ⟨y, ?_, hy'⟩
    exact hy.elim (fun h => P538.retainedCell_subset_star p j z.1 c.key.requests z.2 i h) id
  obtain ⟨y, hy, hy'⟩ := upper_meets (hb.1 _).2.1 hmeet
  have h1 := hz.1.1 i ⟨b.val, hbB⟩ ⟨y, Or.inr hy, hy'⟩
  exact subset_union_right.trans (hz.1.2 i _ h1)

end CriticalFK.P1312
