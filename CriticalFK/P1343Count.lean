import CriticalFK.P1343Chunk

/-! P1343: a slot which is no named end occurs at most once in every list which `rowCount` reads. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1343
open I01 S03 P872 P873 P865 P880

variable {x : PalmSample} {P : ℝ} {m : MosaicMarks}

/-- A state of some caller. -/
def IsState (z : PeelState (ST1.representative x.2.1.1.1)) : Prop := ∃ n l, mosaicState x n l = some z

theorem piece_states (q : MosaicRequests) (i : ℕ) (r : MosaicRequest) {z}
    (h : (readMosaicPiece x P q m i r).before = some z ∨ (readMosaicPiece x P q m i r).after = some z) : IsState z := by
  have jump : ∀ {n κ f k l e}, mosaicJump x n P κ f k = some (l, e) → (mosaicTrace x n)[l]? = some e := by
    intro n κ f k l e h
    obtain ⟨j', -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨e', h2, h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj h
    exact h2
  cases r with
  | fresh a => rcases h with h | h <;> exact ⟨_, _, h⟩
  | sweep a t u => rcases h with h | h <;> exact ⟨_, _, h⟩
  | central t u => rcases h with h | h <;> exact ⟨_, _, h⟩
  | terminal a t => rcases h with h | h <;> exact ⟨_, _, h⟩
  | bridge a κ =>
    unfold readMosaicPiece at h
    dsimp only [MosaicRequest.address] at h
    cases hj : mosaicJump x a P κ false (m.2[i]?.getD 0) with
    | none => rw [hj] at h; rcases h with h | h <;> cases h
    | some je =>
      rw [hj] at h
      rcases h with h | h
      · exact ⟨_, _, h⟩
      · cases Option.some.inj h
        obtain ⟨c, hc⟩ := P1118.caller_of_trace (jump hj)
        exact ⟨a, _, P874.requestState_succ hc (jump hj)⟩
  | face a κ =>
    unfold readMosaicPiece at h
    dsimp only [MosaicRequest.address] at h
    cases hj : mosaicJump x a P κ true (m.2[i]?.getD 0) with
    | none => rw [hj] at h; rcases h with h | h <;> cases h
    | some je =>
      rw [hj] at h
      rcases h with h | h
      · exact ⟨_, _, h⟩
      · cases Option.some.inj h
        obtain ⟨c, hc⟩ := P1118.caller_of_trace (jump hj)
        exact ⟨a, _, P874.requestState_succ hc (jump hj)⟩
  | chunk a κ t u =>
    unfold readMosaicPiece at h
    dsimp only [MosaicRequest.address] at h
    cases hj : mosaicJump x a P κ true (m.2[i]?.getD 0) with
    | none => rw [hj] at h; rcases h with h | h <;> cases h
    | some je =>
      rw [hj] at h
      rcases h with h | h
      · exact ⟨_, _, h⟩
      · cases Option.some.inj h
        obtain ⟨c, hc⟩ := P1118.caller_of_trace (jump hj)
        exact ⟨a, _, P874.requestState_succ hc (jump hj)⟩

theorem state_boundary {z} (h : IsState (x := x) z) : z.disk.boundary.Nodup := by
  obtain ⟨n, l, h⟩ := h
  exact P656.boundary_nodup _ (P1118.state_fit h).injective

theorem state_side {z} (h : IsState (x := x) z) (s : F14.Side) : (z.frame.sideList s).Nodup := by
  obtain ⟨n, l, h⟩ := h
  obtain ⟨c, hc⟩ := P1118.caller_of_state h
  rw [P874.requestState_eq hc] at h
  unfold P874.stateAt at h
  split_ifs at h with h0
  · cases h
    have hn : c.disk.boundary.Nodup := P656.boundary_nodup _ (P1118.mosaicCaller_fit hc).injective
    have key : ∀ (L : List ℕ) (a b : ℕ), L.Nodup → ((frameAt L a b).sideList s).Nodup := by
      intro L a b hL
      have hr : (L.rotate (b % L.length)).Nodup := List.nodup_rotate.2 hL
      cases s with
      | left => exact List.nodup_reverse.2 (hr.sublist (List.drop_sublist _ _))
      | right => exact hr.sublist ((List.drop_sublist _ _).trans (List.take_sublist _ _))
    exact key _ _ _ hn
  · obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨y, -, hv, -⟩ := step_data hc he
    have hn : e.after.frame.slots.Nodup := hv.2.1.2.1
    unfold S08.SlotFrame.slots at hn
    have h1 := (List.nodup_cons.1 hn).2
    cases s with
    | left => exact (List.nodup_append.1 (List.nodup_append.1 h1).1).1
    | right => exact List.nodup_reverse.1 (List.nodup_append.1 h1).2.1

theorem count_le {l : List ℕ} (h : l.Nodup) (v : ℕ) : l.count v ≤ 1 := List.nodup_iff_count_le_one.1 h v

theorem side_count {z} (h : IsState (x := x) z) (s : F14.Side) {v : ℕ} (hv : v ≠ z.frame.active) (hw : v ≠ z.frame.target) :
    (z.frame.active :: (z.frame.sideList s).reverse).count v ≤ 1 ∧
    (z.frame.active :: (z.frame.sideList s).reverse ++ [z.frame.target]).count v ≤ 1 := by
  have h1 := count_le (state_side h s) v
  constructor
  · rw [List.count_cons_of_ne hv.symm, List.count_reverse]; exact h1
  · rw [List.cons_append, List.count_cons_of_ne hv.symm, List.count_append, List.count_reverse,
      List.count_singleton]
    simpa [hw.symm] using h1

/-- Every origin list of a valid piece. -/
theorem bases_count {q : MosaicRequests} {i : ℕ} {r : MosaicRequest} (hv : (readMosaicPiece x P q m i r).Valid P q m)
    {v : ℕ} (h : v ∉ pieceEnds (readMosaicPiece x P q m i r)) (o : Bool) {L : List ℕ}
    (hL : L ∈ portBases (readMosaicPiece x P q m i r) o) : L.count v ≤ 1 := by
  have hst := fun z => piece_states (x := x) (P := P) (m := m) q i r (z := z)
  have hrq : (readMosaicPiece x P q m i r).request = r := request_eq i r
  have hch : r.isChunk = true → ∀ o, (chunkSlots (readMosaicPiece x P q m i r) o).count v ≤ 1 :=
    fun h o => count_le (slots_nodup (chunk_tidy h hv) _ _ _) v
  generalize readMosaicPiece x P q m i r = p at *
  have hz : ∀ z, p.before = some z ∨ p.after = some z → v ≠ z.frame.active ∧ v ≠ z.frame.target := by
    intro z hz
    have hm : z ∈ p.before.toList ++ p.after.toList := by
      rcases hz with hz | hz <;> simp [hz]
    unfold pieceEnds at h
    rw [List.mem_append, not_or, List.mem_flatMap] at h
    have h1 : ∀ w ∈ [z.frame.active, z.frame.target], v ≠ w := by
      rintro w hw rfl
      exact h.1 ⟨z, hm, List.mem_append_left _ hw⟩
    exact ⟨h1 _ (by simp), h1 _ (by simp)⟩
  have hs : ∀ z, p.before = some z ∨ p.after = some z → ∀ L ∈ sideBases z.frame, L.count v ≤ 1 := by
    intro z h1 L hL
    obtain ⟨a, b⟩ := hz z h1
    simp only [sideBases, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl
    · exact (side_count (hst z h1) .left a b).1
    · exact (side_count (hst z h1) .right a b).1
  have hb : L ∈ (p.before.map (fun z => sideBases z.frame)).getD [] → L.count v ≤ 1 := by
    cases hb : p.before with
    | none => simp
    | some z => exact hs z (.inl hb) L
  have ha : L ∈ (p.after.map (fun z => sideBases z.frame)).getD [] → L.count v ≤ 1 := by
    cases ha : p.after with
    | none => simp
    | some z => exact hs z (.inr ha) L
  unfold portBases at hL
  rw [hrq] at hL
  cases o with
  | true =>
    rw [ite_eq_left rfl] at hL
    cases r <;> dsimp only at hL
    case sweep => exact ha hL
    case central | face | chunk =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
      rcases hL with rfl | rfl <;> exact hch rfl _
    all_goals simp at hL
  | false =>
    rw [ite_eq_right (by decide)] at hL
    cases r <;> dsimp only at hL
    case sweep | face | chunk | bridge => exact hb hL
    case terminal =>
      cases ha' : p.after with
      | none => rw [ha'] at hL; simp at hL
      | some z =>
        rw [ha'] at hL
        obtain ⟨a, b⟩ := hz z (.inr ha')
        simp only [Option.map_some, Option.getD_some, List.mem_cons, List.not_mem_nil, or_false] at hL
        rcases hL with rfl | rfl
        · exact (side_count (hst z (.inr ha')) .left a b).2
        · exact (side_count (hst z (.inr ha')) .right a b).1
    all_goals simp at hL

variable {c : FiniteChartCode}

theorem piece_get {h i : ℕ} {p : MosaicPiece x} (hp : (finiteMosaicPieces x P h m)[i]? = some p) :
    ∃ r, (mosaicRequests h)[i]? = some r ∧ p = readMosaicPiece x P (mosaicRequests h) m i r := by
  rw [pieces_get, pieceAt] at hp
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hp
  exact ⟨r, hr, rfl⟩

theorem regular_piece {v : ℕ} (h : RegularSlot c x P m v) {p : MosaicPiece x}
    (hp : p ∈ finiteMosaicPieces x P c.key.requests m) : v ∉ pieceEnds p := by
  intro hv
  refine h ?_
  unfold distinguishedSlots
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨p, hp, hv⟩))

theorem base_count (A : Fine x P (mosaicRequests c.key.requests) m) {v : ℕ} (h : RegularSlot c x P m v)
    (q : BoundaryPort) : (portBase x P c.key.requests m q).count v ≤ 1 := by
  unfold portBase
  cases hp : (finiteMosaicPieces x P c.key.requests m)[q.1]? with
  | none => simp
  | some p =>
    obtain ⟨r, hr, rfl⟩ := piece_get hp
    have h1 := regular_piece h (List.mem_of_getElem? hp)
    change (((portBases _ q.2.1)[q.2.2]?).getD []).count v ≤ 1
    cases hL : (portBases (readMosaicPiece x P (mosaicRequests c.key.requests) m q.1 r) q.2.1)[q.2.2]? with
    | none => simp
    | some L => exact bases_count (A.valid _ r hr) h1 _ (List.mem_of_getElem? hL)

theorem slot_range {l : List ℕ} {v : ℕ} (h : l.count v ≤ 1) : 0 ≤ countSlot l v ∧ countSlot l v ≤ 1 := by
  unfold countSlot; exact ⟨by positivity, by exact_mod_cast h⟩

theorem opt_range {α : Type*} (o : Option α) (f : α → ℤ) (h : ∀ a, o = some a → 0 ≤ f a ∧ f a ≤ 1) :
    0 ≤ (o.map f).getD 0 ∧ (o.map f).getD 0 ≤ 1 := by
  cases o with
  | none => simp
  | some a => exact h a rfl

theorem side_change {p : MosaicPiece x} {a : ℕ} (hp : pieceWithSweep (finiteMosaicPieces x P c.key.requests m) a = some p)
    (s : F14.Side) (v : ℕ) : |sideCount p s v| ≤ 1 := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp (List.mem_filter.1 (List.mem_of_getElem? hp)).1
  obtain ⟨r, -, rfl⟩ := piece_get hi
  have h1 := opt_range (readMosaicPiece x P (mosaicRequests c.key.requests) m i r).after
    (fun z => countSlot (z.frame.sideList s) v) fun z hz => slot_range (count_le (state_side (piece_states _ i r (.inr hz)) s) v)
  have h2 := opt_range (readMosaicPiece x P (mosaicRequests c.key.requests) m i r).before
    (fun z => countSlot (z.frame.sideList s) v) fun z hz => slot_range (count_le (state_side (piece_states _ i r (.inl hz)) s) v)
  unfold sideCount
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- **Row counts of a regular slot.** -/
theorem rowCount_le (A : Fine x P (mosaicRequests c.key.requests) m) {v : ℕ} (h : RegularSlot c x P m v) (q : SlotRowQuery) :
    |rowCount c x P m v q| ≤ 2 := by
  have tr : ∀ s t rev r, |transportCount x P c.key.requests m s t rev r v| ≤ 2 := by
    intro s t rev r
    unfold transportCount
    split
    · simp
    · next a b _ =>
      have h1 := slot_range (((List.take_sublist b.2 _).count_le v).trans (base_count A h t))
      have h2 := slot_range (((List.take_sublist a.2 _).count_le v).trans (base_count A h s))
      rw [abs_le]
      cases rev <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> constructor <;>
        linarith [h1.1, h1.2, h2.1, h2.2]
  have sw : ∀ s a, |((pieceWithSweep (finiteMosaicPieces x P c.key.requests m) a).map fun p => sideCount p s v).getD 0| ≤ 2 := by
    intro s a
    cases hp : pieceWithSweep (finiteMosaicPieces x P c.key.requests m) a with
    | none => simp
    | some p => exact (side_change hp s v).trans (by norm_num)
  have pos : ∀ {k : ℤ}, 0 ≤ k ∧ k ≤ 1 → |k| ≤ 2 := fun {k} hk => abs_le.2 ⟨by linarith [hk.1], by linarith [hk.2]⟩
  cases q with
  | outer a =>
    refine pos (opt_range _ _ fun p hp => ?_)
    obtain ⟨i, r, hi, hr, rfl⟩ := chunk_piece hp
    exact slot_range (count_le (slots_nodup (chunk_tidy hr (A.valid i r hi)) _ _ _) v)
  | left a => exact sw .left a
  | right a => exact sw .right a
  | terminal a =>
    refine pos (opt_range _ _ fun z hz => ?_)
    obtain ⟨p, hp, hz⟩ := Option.bind_eq_some_iff.mp hz
    obtain ⟨r, -, rfl⟩ := piece_get hp
    exact slot_range (count_le (state_boundary (piece_states _ a r (.inr hz))) v)
  | transport s t rev r => exact tr s t rev r
  | threshold s t rev r => exact tr s t rev r

end CriticalFK.P1343
