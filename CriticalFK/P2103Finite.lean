import CriticalFK.P2111Jump
import CriticalFK.P1484Run
import CriticalFK.P1374Touch

/-! P2103, part 1 (one finite map): the cells of a sweep and of a terminal of ANY list of requests, valid or not. A child which is detached at a step of the piece lies in its cell; a child which is detached at another step
does not come near: every point of the cell lies in a flag which is not in the child (`Clear`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2103
open I01 S03 S08 S48 ST1 P1587 P2111

variable {x : PalmSample} {n a : S12.Address}

/-- Every point of A lies in a flag which is not in the disk m. -/
def Clear (m : EmbeddedDisk (ST1.representative x.2.1.1.1)) (A : Set (FlagSphere (ST1.representative x.2.1.1.1).1.val)) : Prop :=
  ∀ y ∈ A, ∃ u, ¬ InD m u ∧ y ∈ range (flagInclusion (ST1.representative x.2.1.1.1).1.val u)

section
variable (hs : mosaicCaller x n = finiteCaller x a)
include hs

theorem trace_caller {k : ℕ} {e} (he : (requestTrace x a)[k]? = some e) : ∃ c, mosaicCaller x n = some c := by
  cases hc : finiteCaller x a with
  | none => simp [requestTrace, hc] at he
  | some c => exact ⟨c, hs.trans hc⟩

/-- What one step exposes is clear of a child of another step. -/
theorem exposed_clear {i k : ℕ} {e e' z} (he : (requestTrace x a)[i]? = some e) (he' : (requestTrace x a)[k]? = some e') (hz : requestState x a i = some z) (hik : i ≠ k)
    {m : EmbeddedDisk (ST1.representative x.2.1.1.1)} {L} (H : Ringed m L) (hm : range m.dart ⊆ range e'.child.dart) : Clear m (exposedOperation x.2.1 z e) := by
  obtain ⟨c, hc⟩ := trace_caller hs he
  rw [← P1374.trace_same hs] at he he'
  rw [← P873.state_same hs] at hz
  have hd := P872.at_disj hc hik
  have hml := hm.trans (P872.child_at hc he')
  have edge : Clear m (activeEdgeTrace z) := by
    intro y hy
    obtain ⟨d, hd1, hy⟩ := mem_iUnion₂.1 hy
    obtain ⟨u, h1, h2⟩ := trace_flag hy
    obtain ⟨z', hz', -, -, hS, -⟩ := P872.step_data hc he
    cases hz.symm.trans hz'
    refine ⟨u, not_in H (fun h => disjoint_left.1 hd ⟨z, e, hz, he, ⟨d, rfl⟩, fun h' => hS.slot _ (Or.inr h') hd1⟩ (hml h)) h1, h2⟩
  have ring : ∀ t, flagInclusion (ST1.representative x.2.1.1.1).1.val t P874.centre ∈ exposedOperation x.2.1 z e → ¬ InD m t := fun t ht ⟨b, hb⟩ =>
    disjoint_left.1 hd (P872.exposed_at hc he hz ht).1 (hml ⟨b, hb⟩)
  intro y hy
  unfold exposedOperation at hy ring
  cases hst : e.step with
  | bridge s j => rw [hst] at hy; exact edge y hy
  | face s runs =>
    rw [hst] at hy ring
    rcases hy with hy | hy
    · obtain ⟨t, ht, hy⟩ := mem_iUnion₂.1 hy
      exact ⟨t, ring t (Or.inl (mem_iUnion₂.2 ⟨t, ht, mem_range_self _⟩)), hy⟩
    · exact edge y hy

/-- A window without the step k is clear of the child of the step k. -/
theorem window_clear {l r k : ℕ} (hk : ¬ (l ≤ k ∧ k < r)) {e'} (he' : (requestTrace x a)[k]? = some e')
    {m : EmbeddedDisk (ST1.representative x.2.1.1.1)} {L} (H : Ringed m L) (hm : range m.dart ⊆ range e'.child.dart) : Clear m (exploredCell x a l r) := by
  rintro y ⟨i, e, h1, h2, he, hy⟩
  have hik : i ≠ k := by rintro rfl; exact hk ⟨h1, h2⟩
  obtain ⟨c, hc⟩ := trace_caller hs he
  rcases hy with hy | ⟨z, hz, hy⟩
  · exact off_steps hc (by rw [P1374.trace_same hs]; exact he) (by rw [P1374.trace_same hs]; exact he') hik H hm y hy
  · exact exposed_clear hs he he' hz hik H hm y hy

/-- What is left at the step l is clear of a child which was detached before. -/
theorem state_clear {l k : ℕ} (hk : k < l) {y} (hy : requestState x a l = some y) {e'} (he' : (requestTrace x a)[k]? = some e')
    {m : EmbeddedDisk (ST1.representative x.2.1.1.1)} {L} (H : Ringed m L) (hm : range m.dart ⊆ range e'.child.dart) : Clear m y.disk.cell := by
  obtain ⟨c, hc⟩ := trace_caller hs he'
  rw [← P1374.trace_same hs] at he'
  rw [← P873.state_same hs] at hy
  have hst : range y.disk.dart ⊆ P872.St x n l := fun d hd => ⟨y, hy, hd⟩
  have h1 : Disjoint (range y.disk.dart) (range m.dart) := ((P872.at_st hc hk).mono (hm.trans (P872.child_at hc he')) hst).symm
  refine off_of H h1 fun h0 => ?_
  have hy' := hy
  rw [P874.requestState_eq hc] at hy'
  simp only [P874.stateAt, (Nat.zero_lt_of_lt hk).ne', ite_false] at hy'
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 hy'
  obtain ⟨z, -, hv, -⟩ := P872.step_data hc he
  exact absurd h0 (P874.valid_pos hv.2.1).ne'

/-- Everything lies in the disk of the caller. -/
theorem state_sub {l : ℕ} {y c} (hy : requestState x a l = some y) (hc : finiteCaller x a = some c) : y.disk.cell ⊆ c.disk.cell :=
  (P1484.state_cover hs (Nat.zero_le l) (y := P873.birth _ c) (by simp [requestState, hc, P873.birth]) hy).1

theorem window_sub {l r : ℕ} {c} (hc : finiteCaller x a = some c) : exploredCell x a l r ⊆ c.disk.cell := by
  rintro y ⟨i, e, h1, h2, he, hy⟩
  obtain ⟨z, hz, h3, h4⟩ := P1484.child_sub hs (Nat.zero_le i) (y := P873.birth _ c) (by simp [requestState, hc, P873.birth]) he
  rcases hy with hy | ⟨z', hz', hy⟩
  · exact h4 (h3 hy)
  · cases hz.symm.trans hz'
    obtain ⟨g1, g2⟩ := P872.request_step hz he
    exact h4 (P1374.exposed_sub g2 g1 hy)

/-- The children of the steps of a sweep lie in its cell. -/
theorem sweep_child {P : ℝ} {q : MosaicRequests} {m : MosaicMarks} {i : ℕ} {t u : MosaicTime} {k : ℕ} (h1 : requestStep x P q m n t ≤ k) (h2 : k < requestStep x P q m n u) {e}
    (he : (requestTrace x a)[k]? = some e) : e.child.cell ⊆ (readMosaicPiece x P q m i (.sweep n t u)).cell := by
  set p := readMosaicPiece x P q m i (.sweep n t u) with hp
  have hev : p.events = ((requestTrace x a).drop (requestStep x P q m n t)).take (requestStep x P q m n u - requestStep x P q m n t) := by
    rw [← P1374.trace_same hs]; rfl
  have hget : p.events[k - requestStep x P q m n t]? = some e := by
    rw [hev, List.getElem?_take, ite_eq_left (by omega), List.getElem?_drop, ← he]
    congr 1; omega
  obtain ⟨hl, hget⟩ := List.getElem?_eq_some_iff.1 hget
  intro y hy
  change y ∈ ⋃ i' : Fin p.events.length, p.events[i'].child.cell ∪ ((p.eventBefore i').map (fun z => exposedOperation x.2.1 z p.events[i'])).getD ∅
  refine mem_iUnion.2 ⟨⟨_, hl⟩, Or.inl ?_⟩
  show y ∈ (p.events[k - requestStep x P q m n t]).child.cell
  rw [hget]; exact hy

theorem sweep_sub {P : ℝ} {q : MosaicRequests} {m : MosaicMarks} {i : ℕ} {t u : MosaicTime} :
    (readMosaicPiece x P q m i (.sweep n t u)).cell ⊆ exploredCell x a (requestStep x P q m n t) (requestStep x P q m n u) :=
  P873.sweep_cell (b := ⟨q, m.2⟩) (u := m.1) hs rfl rfl

theorem terminal_mem {P : ℝ} {q : MosaicRequests} {m : MosaicMarks} {i : ℕ} {t : MosaicTime} :
    (readMosaicPiece x P q m i (.terminal n t)).cell = ((requestState x a (requestStep x P q m n t)).map (·.disk.cell)).getD ∅ := by
  rw [← P873.state_same hs]; rfl
end

end CriticalFK.P2103
