import CriticalFK.P1685Chain
import CriticalFK.P1649Loc
import CriticalFK.P1159Axes
import CriticalFK.P878Rows

/-! P1685: what one step and one sweep do to the slots, and what a valid piece shows of them. -/
noncomputable section
open Set
open scoped Classical BigOperators
namespace CriticalFK.P1685
open I01 S03 ST1 S08 P872 P1312 P875

variable {x : PalmSample} {a : S12.Address} {c : FanCaller (representative x.2.1.1.1)}

theorem side_replace (b : SlotFrame) (s s' : F14.Side) (xs : List ℕ) (e : ℕ) :
    (b.replace s xs e).sideList s' = (if s' = s then xs else b.sideList s') ∧ (b.replace s xs e).active = e ∧
      (b.replace s xs e).target = b.target := by
  cases s <;> cases s' <;> simp [SlotFrame.replace, SlotFrame.sideList]

/-- **Slots which leave at one step and do not go to the child**: the active slot and, at a bridge, the paired one. -/
theorem gone {z : PeelState (representative x.2.1.1.1)} {e} (h : IsPeelEvent x.2.1 z e) :
    ∃ q, (∀ v ∈ z.disk.boundary, v ∉ e.after.disk.boundary → v ∉ e.child.boundary → v = z.frame.active ∨ v = q) ∧
      ((∃ s runs, e.step = .face s runs) → q = z.frame.active) := by
  have hE : ∀ v, v ∈ e.after.disk.boundary ↔ _ := fun v => P1649.mem_boundary h.2.1 (v := v)
  have h4 := h.2.2.1
  have h5 := h.2.2.2.2
  rcases hi : e.instruction with ⟨s, j, p⟩ | ⟨s, k, xs, o⟩
  · rw [hi] at h4
    have hs : e.step = .bridge s j := by
      rw [hi] at h5
      cases hs : e.step with
      | bridge s' j' => rw [hs] at h5; obtain ⟨rfl, rfl, -⟩ := h5; rfl
      | face => rw [hs] at h5; exact h5.elim
    refine ⟨p, fun v hv h1 h2 => ?_, fun ⟨s', r, h'⟩ => by rw [hs] at h'; cases h'⟩
    change bridgeSlots _ _ _ _ = _ at h4
    rw [P160.bridge_eq] at h4
    split_ifs at h4 with g1 g2
    obtain ⟨d, hd, h4⟩ := Option.bind_eq_some_iff.1 h4
    obtain ⟨b, hb, h4⟩ := Option.bind_eq_some_iff.1 h4
    split_ifs at h4 with g3
    have h4 := Option.some.inj h4
    rw [hE, ← h4] at h1
    obtain ⟨-, r2, r3⟩ := side_replace z.frame s s ((z.frame.sideList s).take ((z.frame.sideList s).length - j - 2)) b
    rw [r2, r3] at h1
    push Not at h1
    rcases (P1649.mem_boundary h.1).1 hv with hv | hv | ⟨s', m, hv⟩
    · exact .inl hv
    · exact absurd hv h1.2.1
    · have h6 := h1.2.2 s' m
      rw [(side_replace _ _ _ _ _).1] at h6
      split_ifs at h6 with e1
      · subst e1
        by_cases m1 : m < (z.frame.sideList s').length - j - 2
        · rw [List.getElem?_take_of_lt m1] at h6; exact absurd hv h6
        by_cases m2 : m = (z.frame.sideList s').length - j - 2
        · subst m2; exact absurd (Option.some.inj (hv.symm.trans hb)) h1.1
        by_cases m3 : m = (z.frame.sideList s').length - j - 1
        · subst m3; exact .inr ((Option.some.inj (hv.symm.trans hd)).trans g3.1)
        · exact absurd ((P876.child_mem h hs v).2 ⟨m, by omega, hv⟩) h2
      · exact absurd hv h6
  · rw [hi] at h4
    refine ⟨z.frame.active, fun v hv h1 _ => ?_, fun _ => rfl⟩
    left
    change faceSlots _ _ _ _ _ = _ at h4
    rw [P160.face_eq] at h4
    split_ifs at h4 with g1 g2 g3 g4
    · obtain ⟨b, hb, h4⟩ := Option.bind_eq_some_iff.1 h4
      split_ifs at h4
      have h4 := Option.some.inj h4
      rw [hE, ← h4] at h1
      obtain ⟨-, r2, r3⟩ := side_replace z.frame s s (z.frame.sideList s).dropLast b
      rw [r2, r3] at h1
      push Not at h1
      rcases (P1649.mem_boundary h.1).1 hv with hv | hv | ⟨s', m, hv⟩
      · exact hv
      · exact absurd hv h1.2.1
      · have h6 := h1.2.2 s' m
        rw [(side_replace _ _ _ _ _).1] at h6
        split_ifs at h6 with e1
        · subst e1
          rw [List.getLast?_eq_getElem?] at hb
          have hl := (List.getElem?_eq_some_iff.1 hv).1
          by_cases m1 : m < (z.frame.sideList s').length - 1
          · rw [List.dropLast_eq_take, List.getElem?_take_of_lt m1] at h6; exact absurd hv h6
          · obtain rfl : m = (z.frame.sideList s').length - 1 := by omega
            exact absurd (Option.some.inj (hv.symm.trans hb)) h1.1
        · exact absurd hv h6
    · obtain ⟨b, hb, h4⟩ := Option.bind_eq_some_iff.1 h4
      have h4 := Option.some.inj h4
      rw [hE, ← h4] at h1
      obtain ⟨-, r2, r3⟩ := side_replace z.frame s s (z.frame.sideList s ++ xs.dropLast) b
      rw [r2, r3] at h1
      push Not at h1
      rcases (P1649.mem_boundary h.1).1 hv with hv | hv | ⟨s', m, hv⟩
      · exact hv
      · exact absurd hv h1.2.1
      · have h6 := h1.2.2 s' m
        rw [(side_replace _ _ _ _ _).1] at h6
        split_ifs at h6 with e1
        · subst e1
          rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hv).1] at h6
          exact absurd hv h6
        · exact absurd hv h6

/-- The boundary and the side lists of a state have no repetition. -/
theorem state_nodup (hc : mosaicCaller x a = some c) {l : ℕ} {z} (hz : mosaicState x a l = some z) :
    z.disk.boundary.Nodup ∧ ∀ s, (z.frame.sideList s).Nodup := by
  rcases Nat.eq_zero_or_pos (mosaicTrace x a).length with h0 | h0
  · have hl := P1374.state_length (by rw [hz]; rfl)
    obtain rfl : l = 0 := by omega
    rw [P874.requestState_zero hc] at hz
    cases hz
    have hb := P656.boundary_nodup c.disk (P1649.caller_valid c hc).1
    refine ⟨hb, fun s => ?_⟩
    have hr : ∀ t, (c.disk.boundary.rotate t).Nodup := fun t => List.nodup_rotate.2 hb
    cases s with
    | left => exact List.nodup_reverse.2 ((List.drop_sublist _ _).nodup (hr _))
    | right => exact ((List.drop_sublist _ _).trans (List.take_sublist _ _)).nodup (hr _)
  · have hv := P1649.valid_state hc h0 hz
    refine ⟨P656.boundary_nodup _ hv.1, fun s => List.nodup_iff_getElem?_ne_getElem?.2 fun i j hij hj h => ?_⟩
    have h1 := List.getElem?_eq_getElem hj
    have := (P1230.sides_disjoint hv.2.1 (h.trans h1) h1).2
    omega

/-- A label of a dart. -/
def Real (M : Decorated n) (v : ℕ) : Prop := ∃ d : TutteSide M, sideNumber d = v

theorem boundary_real {n : ℕ+} {M : Decorated n} {D : EmbeddedDisk M} {v : ℕ} (h : v ∈ D.boundary) : Real M v := by
  obtain ⟨d, -, hd⟩ := P1312.mem_boundary.1 h
  exact ⟨_, hd⟩

/-- The edge with the label `v` lies in the piece. -/
def On (p : MosaicPiece x) (v : ℕ) : Prop := Real (representative x.2.1.1.1) v ∧ Lies (representative x.2.1.1.1) p.cell v

section piece
variable {P : ℝ} {h : ℕ} {m : MosaicMarks} {i : ℕ} {p : MosaicPiece x}

theorem piece_read (hp : (finiteMosaicPieces x P h m)[i]? = some p) :
    (mosaicRequests h)[i]? = some p.request ∧ p = readMosaicPiece x P (mosaicRequests h) m i p.request := by
  rw [P874.pieces_get] at hp
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 hp
  rw [P564.readMosaicPiece_request]
  exact ⟨hq, rfl⟩

/-- A valid sweep. -/
theorem sweep_data (hp : (finiteMosaicPieces x P h m)[i]? = some p) (hv : p.Valid P (mosaicRequests h) m)
    (hq : p.request.isSweep = true) : ∃ a c l r z w, mosaicCaller x a = some c ∧ l < r ∧ 0 < (mosaicTrace x a).length ∧
      mosaicState x a l = some z ∧ mosaicState x a r = some w ∧ p.before = some z ∧ p.after = some w ∧
      (∃ t u, p.request = .sweep a t u) ∧ ∀ v, ¬(v ∈ z.disk.boundary ↔ v ∈ w.disk.boundary) → On p v := by
  obtain ⟨-, hp⟩ := piece_read hp
  cases hr : p.request with
  | sweep a t u =>
    rw [hr] at hp
    obtain ⟨-, hb, ha, h1⟩ := hv
    rw [hr] at h1
    obtain ⟨-, -, hlt, hlen⟩ := h1
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 hb
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 ha
    have hz' : mosaicState x a p.first = some z := by rw [← hz, hp]; rfl
    have hw' : mosaicState x a p.last = some w := by rw [← hw, hp]; rfl
    obtain ⟨c, hc⟩ := caller_of_state (x := x) (n := a) (l := p.first) (by rw [hz']; rfl)
    have hl := P1374.state_length (by rw [hw']; rfl)
    refine ⟨a, c, p.first, p.last, z, w, hc, hlt, by omega, hz', hw', hz, hw, ⟨t, u, rfl⟩, fun v hne => ⟨?_, ?_⟩⟩
    · by_cases h2 : v ∈ z.disk.boundary
      · exact boundary_real h2
      · exact boundary_real (by_contra fun h3 => hne (iff_of_false h2 h3))
    · obtain ⟨j, h1, h2, z1, e, hz1, he, hj⟩ := sweep_label hc (p.last - p.first) hz'
        (by rw [show p.first + (p.last - p.first) = p.last by omega]; exact hw') (by omega) hne
      refine hj.mono ?_
      have := sweep_covers hc P (mosaicRequests h) m i t u (l := j) (by rw [← hp]; exact h1) (by rw [← hp]; omega) he hz1
      rwa [← hp] at this
  | _ => rw [hr] at hq; cases hq

/-- A valid jump. -/
theorem jump_data (hp : (finiteMosaicPieces x P h m)[i]? = some p) (hv : p.Valid P (mosaicRequests h) m)
    (hq : p.request.isJump = true) : ∃ a c l z e, mosaicCaller x a = some c ∧ mosaicState x a l = some z ∧
      (mosaicTrace x a)[l]? = some e ∧ IsPeelEvent x.2.1 z e ∧ Exact z.disk ∧ p.before = some z ∧ p.after = some e.after ∧
      p.events = [e] ∧ (p.request.isChunk = true → (∃ s runs, e.step = .face s runs) ∧ p.panel = facePanel x.2.1 z e ∧
        (facePanel x.2.1 z e).slice p.outerStart p.outerStop ⊆ p.cell) := by
  obtain ⟨-, hp⟩ := piece_read hp
  have key : ∀ (a : S12.Address) (ε : ℚ) (f : Bool) (l : ℕ) e, p.before.isSome →
      mosaicJump x a P ε f (m.2[i]?.getD 0) = some (l, e) → p.before = mosaicState x a l → ∃ c z,
      mosaicCaller x a = some c ∧ mosaicState x a l = some z ∧ (mosaicTrace x a)[l]? = some e ∧
      IsPeelEvent x.2.1 z e ∧ Exact z.disk ∧ p.before = some z ∧ (f = true → ∃ s runs, e.step = .face s runs) := by
    intro a ε f l e hs hj hb
    obtain ⟨he, hf⟩ := jump_get hj
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 hs
    obtain ⟨c, hc⟩ := caller_of_state (x := x) (n := a) (l := l) (by rw [← hb, hz]; rfl)
    obtain ⟨z', hz', h1, h2, -⟩ := step_data hc he
    exact ⟨c, z', hc, hz', he, h1, h2, hb.trans hz', hf⟩
  have hs := hv.2.1
  cases hr : p.request with
  | bridge a ε =>
    rw [hr] at hp
    cases hj : mosaicJump x a P ε false (m.2[i]?.getD 0) with
    | none => rw [hp] at hs; simp [readMosaicPiece, MosaicRequest.address, hj] at hs
    | some je =>
      obtain ⟨l, e⟩ := je
      simp only [readMosaicPiece, MosaicRequest.address, hj] at hp
      obtain ⟨c, z, h1, h2, h3, h4, h5, h6, -⟩ := key a ε false l e hs hj (by rw [hp])
      exact ⟨a, c, l, z, e, h1, h2, h3, h4, h5, h6, by rw [hp], by rw [hp], fun h => by cases h⟩
  | face a ε =>
    rw [hr] at hp
    cases hj : mosaicJump x a P ε true (m.2[i]?.getD 0) with
    | none => rw [hp] at hs; simp [readMosaicPiece, MosaicRequest.address, hj] at hs
    | some je =>
      obtain ⟨l, e⟩ := je
      simp only [readMosaicPiece, MosaicRequest.address, hj] at hp
      obtain ⟨c, z, h1, h2, h3, h4, h5, h6, h7⟩ := key a ε true l e hs hj (by rw [hp])
      have hev : p.events = [e] := by rw [hp]
      have hP := panel_of (fun t u h => by rw [hr] at h; cases h) h6 hev
      refine ⟨a, c, l, z, e, h1, h2, h3, h4, h5, h6, by rw [hp], hev, fun _ => ⟨h7 rfl, hP, ?_⟩⟩
      have hcell : p.cell = p.panel.slice 0 p.panel.outer := by unfold MosaicPiece.cell; rw [hr]
      rw [hcell, hP]
      obtain ⟨s, runs, hs⟩ := h7 rfl
      intro y hy
      obtain ⟨t, ⟨k, -, -, u, hu, htu⟩, hy⟩ := mem_iUnion₂.1 hy
      exact mem_iUnion₂.2 ⟨t, ⟨k, Nat.zero_le _, panel_bound hs k, u, hu, htu⟩, hy⟩
  | chunk a ε t u =>
    rw [hr] at hp
    cases hj : mosaicJump x a P ε true (m.2[i]?.getD 0) with
    | none => rw [hp] at hs; simp [readMosaicPiece, MosaicRequest.address, hj] at hs
    | some je =>
      obtain ⟨l, e⟩ := je
      simp only [readMosaicPiece, MosaicRequest.address, hj] at hp
      obtain ⟨c, z, h1, h2, h3, h4, h5, h6, h7⟩ := key a ε true l e hs hj (by rw [hp])
      have hev : p.events = [e] := by rw [hp]
      have hP := panel_of (fun t u h => by rw [hr] at h; cases h) h6 hev
      refine ⟨a, c, l, z, e, h1, h2, h3, h4, h5, h6, by rw [hp], hev, fun _ => ⟨h7 rfl, hP, ?_⟩⟩
      have hcell : p.cell = p.panel.slice p.outerStart p.outerStop := by unfold MosaicPiece.cell; rw [hr]
      rw [hcell, hP]
  | _ => rw [hr] at hq; cases hq

/-- **A valid slice of a ring.** -/
theorem chunk_data (hp : (finiteMosaicPieces x P h m)[i]? = some p) (hv : p.Valid P (mosaicRequests h) m)
    (hq : p.request.isChunk = true) : Fine p.panel ∧ p.panel.slice p.outerStart p.outerStop ⊆ p.cell ∧
      ∀ lo hi k v, lo ≤ p.panel.baseIndex k → p.panel.baseIndex k < hi → p.panel.label k = some v →
        Lies (representative x.2.1.1.1) (p.panel.slice lo hi) v := by
  by_cases hj : p.request.isJump = true
  · obtain ⟨a, c, l, z, e, -, -, -, h4, h5, -, -, -, h9⟩ := jump_data hp hv hj
    obtain ⟨-, h10, h11⟩ := h9 hq
    rw [h10]
    exact ⟨face_fine h5 h4, h11, fun lo hi k v a b c => panel_label h5 a b c⟩
  · cases hr : p.request with
    | central t u =>
      have hP : p.panel = centralPanel x := by unfold MosaicPiece.panel; rw [hr]
      have hcell : p.cell = p.panel.slice p.outerStart p.outerStop := by unfold MosaicPiece.cell; rw [hr]
      rw [hcell, hP]
      exact ⟨central_fine x, subset_rfl, fun lo hi k v a b c => central_label x a b c⟩
    | _ => rw [hr] at hq hj; simp [MosaicRequest.isChunk, MosaicRequest.isJump] at hq hj

theorem opens_real {n : ℕ+} {M : Decorated n} {u : Flag n} {v : ℕ} (h : Opens M u v) : Real M v := by
  obtain ⟨_, q, -, -, h⟩ := h; exact ⟨_, h⟩

/-- An entry of an interface of a slice lies in the piece. -/
theorem slice_on (hp : (finiteMosaicPieces x P h m)[i]? = some p) (hv : p.Valid P (mosaicRequests h) m)
    (hq : p.request.isChunk = true) {o : Bool} {v : ℕ} (h1 : v ∈ sliceLabels p o) : On p v := by
  obtain ⟨h2, h3, h4⟩ := chunk_data hp hv hq
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h1
  obtain ⟨k, a1, a2, a3⟩ := interface_mem hb
  obtain ⟨u, -, hu⟩ := h2.opens k _ a3
  exact ⟨opens_real hu, (h4 _ _ k _ a1 a2 a3).mono h3⟩

theorem slice_eq (p : MosaicPiece x) (o : Bool) : sliceLabels p o = ((List.finRange p.panel.length).filter fun k =>
    p.outerStart ≤ p.panel.baseIndex k ∧ p.panel.baseIndex k < p.outerStop ∧ p.panel.outerBase k = o).filterMap p.panel.label := by
  unfold sliceLabels RingPanel.interface
  rw [List.zipIdx_map_fst]

theorem slice_nodup (hf : Fine p.panel) (o : Bool) : (sliceLabels p o).Nodup := by
  rw [slice_eq]
  exact List.Nodup.filterMap (fun k k' v h1 h2 => hf.same h1 h2) ((List.nodup_finRange _).filter _)

end piece
end CriticalFK.P1685
