import CriticalFK.P874Ring
import CriticalFK.P874Trace

/-! P874: at one caller, the sweep up to a designated jump, the jump, its child
and the survivor after it contain every flag of the disk. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P874
open I01 S03

variable {x : PalmSample}

/-- The request of a jump of kind `f`. -/
def jumpReq (f : Bool) (b : S12.Address) (ε : ℚ) : MosaicRequest :=
  if f then .face b ε else .bridge b ε

abbrev flagRange (x : PalmSample) (t : ST1.Flag (ST4.size x.1)) :=
  range (ST1.flagInclusion (ST1.representative x.2.1.1.1).1.val t)

theorem requestJump_spec {b : S12.Address} {P : ℝ} {ε : ℚ} {f : Bool} {r s : ℕ} {e}
    (h : mosaicJump x b P ε f r = some (s, e)) :
    (mosaicJumpIndices x b P ε f)[r]? = some s ∧ (mosaicTrace x b)[s]? = some e ∧
      ((∃ side runs, e.step = .face side runs) → f = true) := by
  unfold mosaicJump at h
  cases h1 : (mosaicJumpIndices x b P ε f)[r]? with
  | none => simp [h1] at h
  | some i =>
    cases h2 : (mosaicTrace x b)[i]? with
    | none => simp [h1, h2] at h
    | some d =>
      simp only [h1, h2, bind, Option.bind, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨rfl, h2, ?_⟩
      rintro ⟨side, runs, hs⟩
      have hm := (List.mem_filter.mp (List.mem_of_getElem? h1)).2
      simp only [h2, Option.map_some, hs] at hm
      simpa using (of_decide_eq_true hm).1

theorem designated {b : S12.Address} {P : ℝ} {ε : ℚ} {f : Bool} {s i : ℕ}
    {q : MosaicRequests} {m : MosaicMarks} (hq : q[i]? = some (jumpReq f b ε))
    (h : (mosaicJumpIndices x b P ε f)[m.2[i]?.getD 0]? = some s) :
    designatedStep x P q m b i = some s := by
  unfold designatedStep
  cases f <;> simp [hq, jumpReq] <;> exact h

/-- What the sweep over the steps `0 ≤ i < s` contains. -/
def sweepPiece (x : PalmSample) (b : S12.Address) (u : MosaicTime) (s : ℕ) : MosaicPiece x :=
  ⟨.sweep b .start u, 0, s, mosaicState x b 0, mosaicState x b s,
    ((mosaicTrace x b).drop 0).take (s-0), 0, 0⟩

def jumpPiece (x : PalmSample) (b : S12.Address) (f : Bool) (ε : ℚ) (s : ℕ)
    (e : PeelEvent (ST1.representative x.2.1.1.1)) : MosaicPiece x :=
  ⟨jumpReq f b ε, s, s+1, mosaicState x b s, some e.after, [e], 0,
    (match e.step with | .face _ v => v | _ => []).length⟩

def stopPiece (x : PalmSample) (b : S12.Address) (u : MosaicTime) (s : ℕ) : MosaicPiece x :=
  ⟨.terminal b u, s, s, mosaicState x b s, mosaicState x b s, [], 0, 0⟩

theorem sweep_mem {b : S12.Address} {u : MosaicTime} {s i : ℕ} (hi : i < s) {e y}
    (he : (mosaicTrace x b)[i]? = some e) (hy : mosaicState x b i = some y)
    (hb : ∃ c, mosaicCaller x b = some c) :
    e.child.cell ∪ exposedOperation x.2.1 y e ⊆ (sweepPiece x b u s).cell := by
  obtain ⟨c, hc⟩ := hb
  have hE : ∀ j, j < s → (sweepPiece x b u s).events[j]? = (mosaicTrace x b)[j]? := by
    intro j hj
    simp [sweepPiece, List.getElem?_take, hj]
  have hlt : i < (sweepPiece x b u s).events.length := by
    by_contra hn
    have := List.getElem?_eq_none (not_lt.mp hn)
    rw [hE i hi, he] at this
    cases this
  have h1 : (sweepPiece x b u s).events[i] = e := by
    have := List.getElem?_eq_getElem hlt
    rw [hE i hi, he] at this
    exact (Option.some.inj this).symm
  have h2 : (sweepPiece x b u s).eventBefore i = some y := by
    unfold MosaicPiece.eventBefore
    split_ifs with h0
    · subst h0; exact hy
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
      rw [requestState_eq hc] at hy
      rw [Nat.succ_sub_one, hE j (by omega)]
      simpa [stateAt] using hy
  intro p hp
  change p ∈ ⋃ j : Fin (sweepPiece x b u s).events.length,
    (sweepPiece x b u s).events[j].child.cell ∪
      (((sweepPiece x b u s).eventBefore j).map
        (fun z => exposedOperation x.2.1 z (sweepPiece x b u s).events[j])).getD ∅
  refine mem_iUnion.mpr ⟨⟨i, hlt⟩, ?_⟩
  simp only [Fin.getElem_fin, h1, h2, Option.map_some, Option.getD_some]
  exact hp

theorem stop_cell {b : S12.Address} {u : MosaicTime} {s : ℕ} {y}
    (hy : mosaicState x b s = some y) : (stopPiece x b u s).cell = y.disk.cell := by
  change (((mosaicState x b s).map (·.disk.cell)).getD ∅) = _
  rw [hy]; rfl

theorem jump_cell {b : S12.Address} {ε : ℚ} {s : ℕ} {e y}
    (hy : mosaicState x b s = some y) :
    (jumpPiece x b true ε s e).cell =
      (facePanel x.2.1 y e).slice 0 (facePanel x.2.1 y e).outer := by
  have hp : (jumpPiece x b true ε s e).panel = facePanel x.2.1 y e := by
    simp [MosaicPiece.panel, jumpPiece, jumpReq, hy]
  change (jumpPiece x b true ε s e).panel.slice 0 (jumpPiece x b true ε s e).panel.outer = _
  rw [hp]

/-- All flags of the caller, up to step `s`. -/
theorem prefix_cover {b : S12.Address} {c} (hc : mosaicCaller x b = some c) (hg : Good c.disk)
    (u : MosaicTime) (s : ℕ) : ∀ i ≤ s, ∀ y, mosaicState x b i = some y →
      Good y.disk ∧ ∀ t, Has c.disk t →
        Has y.disk t ∨ flagRange x t ⊆ (sweepPiece x b u s).cell := by
  intro i
  induction i with
  | zero =>
    intro _ y hy
    rw [requestState_zero hc] at hy
    cases hy
    exact ⟨hg, fun t ht => Or.inl ht⟩
  | succ i ih =>
    intro hi y hy
    cases he : (mosaicTrace x b)[i]? with
    | none =>
      rw [requestState_eq hc] at hy
      simp [stateAt, he] at hy
    | some e =>
      rw [requestState_succ hc he] at hy
      cases hy
      obtain ⟨z, hz, hv⟩ := request_event hc he
      obtain ⟨g1, h1⟩ := ih (by omega) z hz
      obtain ⟨g2, g3, h2⟩ := event_cover g1 hv
      refine ⟨g3, fun t ht => ?_⟩
      have hsw := sweep_mem (u := u) (show i < s by omega) he hz ⟨c, hc⟩
      rcases h1 t ht with h | h
      · rcases h2 t h with h | h | ⟨⟨side, runs, hs⟩, h⟩
        · exact Or.inr (((g2.range_subset h).trans subset_union_left).trans hsw)
        · exact Or.inl h
        · refine Or.inr ((h.trans ?_).trans (subset_union_right.trans hsw))
          unfold exposedOperation
          rw [hs]
          exact subset_union_left
      · exact Or.inr h

/-- Sweep, jump, child, survivor. -/
theorem level_cover {b : S12.Address} {c} (hc : mosaicCaller x b = some c) (hg : Good c.disk)
    (u v : MosaicTime) {P : ℝ} {ε : ℚ} {f : Bool} {r s : ℕ} {e}
    (h : mosaicJump x b P ε f r = some (s, e)) :
    Good e.child ∧ ∀ t, Has c.disk t → Has e.child t ∨
      flagRange x t ⊆ (sweepPiece x b u s).cell ∨ flagRange x t ⊆ (jumpPiece x b f ε s e).cell ∨
      flagRange x t ⊆ (stopPiece x b v (s+1)).cell := by
  obtain ⟨-, he, hf⟩ := requestJump_spec h
  obtain ⟨y, hy, hv⟩ := request_event hc he
  obtain ⟨g1, h1⟩ := prefix_cover hc hg u s s le_rfl y hy
  obtain ⟨g2, g3, h2⟩ := event_cover g1 hv
  refine ⟨g2, fun t ht => ?_⟩
  rcases h1 t ht with h | h
  · rcases h2 t h with h | h | ⟨hs, h⟩
    · exact Or.inl h
    · right; right; right
      rw [stop_cell (requestState_succ hc he)]
      exact g3.range_subset h
    · right; right; left
      rw [hf hs, jump_cell hy]
      exact h
  · exact Or.inr (Or.inl h)

end CriticalFK.P874
