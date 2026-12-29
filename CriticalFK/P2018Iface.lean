import CriticalFK.P2018Placed

/-! P2018. Each interface of a chart meets the rim of a caller below or apart in few arcs with one direction. One chart. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2018
open I01 S08 S03 P799 P965 P872 P865 P1514 P1893
open P873 (child nameDarts IsCentral)
open P1302 (callers readsTarget)
open P1751 (requests)
open P1647 (old_state old_mem slot_of mosaic_valid valid_state Rel)
open P1981 (caller trace_pos kid_reads kid_mem)
open P1925 (Step)

variable {ch : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x : PalmSample} {n a : S12.Address} {l l' i k K N M : ℕ} {E : List ℕ}

theorem step_nil {up : Bool} : Fol 0 E (Step up []) := step_none fun _ _ _ h => by simp at h

/-- The new slots on the two sides of a state. -/
theorem fresh_fol {z : PeelState (ST1.representative x.2.1.1.1)} (hz : z.Valid) (h : Fol K E (Link z.disk.boundary)) {F : List ℕ}
    (h' : Fol M E (Link F)) (k : ℕ) : ∃ up, Fol (K + 4 + M) E (Step up (((z.freshSides F)[k]?).getD [])) := by
  have key : ∀ s : F14.Side, Fol (K + 4 + M) E (Step (decide (s = .left)) ((sideLabels z.frame s).filter fun a => a.1 ∉ F)) := fun s =>
    (h.steps (side_step hz s) fun v _ i hi => sideLabels_mem hz hi).filter h'
  rcases k with _ | _ | k
  · exact ⟨_, key .left⟩
  · exact ⟨_, key .right⟩
  · exact ⟨true, by simpa [PeelState.freshSides] using step_nil.mono (Nat.zero_le _)⟩

theorem fresh_none {z : PeelState (ST1.representative x.2.1.1.1)} (hz : z.Valid) {F : List ℕ} (h : ∀ v ∈ E, v ∈ z.disk.boundary → v ∈ F) {k v i : ℕ}
    (hv : v ∈ E) (h1 : (v, i) ∈ ((z.freshSides F)[k]?).getD []) : False := by
  have key : ∀ s : F14.Side, (v, i) ∉ (sideLabels z.frame s).filter fun a => a.1 ∉ F := fun s h2 => by
    rw [List.mem_filter] at h2
    exact (by simpa using h2.2 : v ∉ F) (h v hv (sideLabels_mem hz h2.1))
  rcases k with _ | _ | k
  · exact key .left h1
  · exact key .right h1
  · simp [PeelState.freshSides] at h1

/-- The left side of a state, from the active slot to the target. -/
theorem way_step {z : PeelState (ST1.representative x.2.1.1.1)} (hz : z.Valid) :
    Fol 8 z.disk.boundary (Step true (z.frame.active :: z.frame.left.reverse ++ [z.frame.target]).zipIdx) := by
  have hm : ∀ t i, (t, i) ∈ (z.frame.active :: z.frame.left.reverse ++ [z.frame.target]).zipIdx ↔
      (t, i) ∈ sideLabels z.frame .left ∨ (t = z.frame.target ∧ i = z.frame.left.length + 1) := by
    intro t i
    rw [List.zipIdx_append, List.mem_append]
    refine or_congr Iff.rfl ?_
    simp [List.zipIdx_cons, Prod.ext_iff]
  refine ((side_step hz .left).and (state_nb hz)).imp fun v v' _ ⟨h1, h2⟩ => ?_
  have ht : v ≠ z.frame.target ∧ v' ≠ z.frame.target := by
    obtain ⟨h, ⟨a, b⟩ | ⟨a, b⟩⟩ := h2
    · exact ⟨P1649.target_side hz.2.1 (s := .left) a, P1649.target_side hz.2.1 (s := .left) b⟩
    · exact ⟨P1649.target_side hz.2.1 (s := .right) a, P1649.target_side hz.2.1 (s := .right) b⟩
  simp only [Step, hm, ht.1, ht.2, false_and, or_false]
  exact h1

theorem way_mem {z : PeelState (ST1.representative x.2.1.1.1)} (hz : z.Valid) {v i : ℕ}
    (h : (v, i) ∈ (z.frame.active :: z.frame.left.reverse ++ [z.frame.target]).zipIdx) : v ∈ z.disk.boundary := by
  have h := (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 h))
  simp only [List.mem_append, List.mem_cons, List.mem_reverse, List.not_mem_nil, or_false] at h
  rcases h with (h | h) | h
  · exact (P1649.mem_boundary hz).2 (.inl h)
  · obtain ⟨g, hg⟩ := List.mem_iff_getElem?.1 h
    exact (P1649.mem_boundary hz).2 (.inr (.inr ⟨.left, g, hg⟩))
  · exact (P1649.mem_boundary hz).2 (.inr (.inl h))

theorem arc_mem {B : List ℕ} {f : ℕ → ℕ} {u w v i : ℕ} (h : ∀ r < w, f r < B.length) (hv : (v, i) ∈ (arc B f u w).zipIdx) : v ∈ B := by
  obtain ⟨h1, h2⟩ := P1648.get_range.1 (List.mem_zipIdx_iff_getElem?.1 hv)
  have h3 := h (u + i) (by omega)
  rw [List.getElem?_eq_getElem h3, Option.getD_some] at h2
  rw [show v = B[f (u + i)] from h2.symm]; exact List.getElem_mem h3

/-- Slices read forwards and backwards. -/
theorem fwd_fol {B : List ℕ} (hB : B.Nodup) (h : Fol K E (Link B)) {u w : ℕ} (hw : w ≤ B.length) : Fol (K + 3) E (Step true (arc B id u w).zipIdx) :=
  (h.steps (arc_up (P1648.fwd_rel hB hw rfl)) fun _ _ _ hi => arc_mem (fun r hr => hr.trans_le hw) hi).mono (by omega)

theorem back_fol {B : List ℕ} (hB : B.Nodup) (h : Fol K E (Link B)) {N u w : ℕ} (hN : B.length = N) (hw : w ≤ N) :
    Fol (K + 3) E (Step false (arc B (fun r => (N - r) % N) u w).zipIdx) :=
  h.steps (arcs_down (min_le_left _ _) (P1648.back_rel hB hN hw rfl)) fun _ _ _ hi =>
    arc_mem (fun r hr => by rw [hN]; exact Nat.mod_lt _ (by omega)) hi

theorem valid_len {z : PeelState (ST1.representative x.2.1.1.1)} (hz : z.Valid) (s : F14.Side) : (z.frame.sideList s).length + 2 ≤ z.disk.boundary.length := by
  obtain ⟨-, -, i, h⟩ := hz
  have := congrArg List.length h
  simp only [SlotFrame.slots, List.length_reverse, List.length_cons, List.length_append, List.length_rotate, List.length_nil] at this
  cases s <;> simp only [SlotFrame.sideList] <;> omega

/-- **Interfaces which a ring slice creates.** -/
theorem ring_fol (D : Draft ch P m x) {r : MosaicRequest} (hi : (requests ch)[i]? = some r) (hr : isRing r = true) (H : Placed K x r.address E) (k : ℕ) :
    ∃ up, Fol (2 * K + 12) E (Step up (chartInterface x P ch.key.requests m (i, true, k))) := by
  have hj := (ring_jump hr).1
  obtain ⟨c, hc⟩ := caller D (P1981.mem_of hi)
  have h0 := trace_pos D (P1981.reads_jump hi hj)
  obtain ⟨z, e, s, runs, ⟨h1, h2⟩, -, h3, h4, h5, ⟨ρ, h6, h7⟩, h8, h9⟩ := P1648.face_read hi hr (P1981.legal D hi)
  obtain ⟨z', hz', hv, -, -, hs⟩ := step_data hc h2
  cases h1.symm.trans hz'
  have vw := valid_state hc h0 hs
  obtain ⟨-, k2⟩ := P1645.step_lengths h1 h2
  obtain ⟨k3, k4, -⟩ := k2 s runs h3
  rw [P1649.sideLen_eq hs] at k4
  have k5 := valid_len vw s
  rcases k with _ | _ | k
  · refine ⟨true, ((H.state hs).steps (M := 2) ?_ fun v _ i hi => ?_).mono (by omega)⟩
    · have e1 : (if s = .left then List.range' ⌊(runs.length : ℝ) * (cuts m r).1⌋₊ (⌊(runs.length : ℝ) * (cuts m r).2⌋₊ - ⌊(runs.length : ℝ) * (cuts m r).1⌋₊)
          else List.range' (runs.length - ⌊(runs.length : ℝ) * (cuts m r).2⌋₊) (⌊(runs.length : ℝ) * (cuts m r).2⌋₊ - ⌊(runs.length : ℝ) * (cuts m r).1⌋₊)) =
          List.range' (P1648.low0 s runs.length ⌊(runs.length : ℝ) * (cuts m r).1⌋₊ ⌊(runs.length : ℝ) * (cuts m r).2⌋₊)
            (⌊(runs.length : ℝ) * (cuts m r).2⌋₊ - ⌊(runs.length : ℝ) * (cuts m r).1⌋₊) := by
        unfold P1648.low0; split_ifs <;> rfl
      rw [e1] at h7
      refine arc_up (P1648.outer_rel (nodup vw) h6 ?_ h7)
      unfold P1648.low0; split_ifs <;> omega
    · rw [h7, List.mem_filter] at hi
      simpa using hi.2
  · refine ⟨false, ?_⟩
    rw [h8]
    have hle := (P1648.inner_mono (facePanel x.2.1 z e) h5).trans (P1646.Gap5_of.2 _ _ _ z e s runs h1 h2 h3).2.1.le
    refine (back_fol (P656.boundary_nodup _ ?_) (H.jump h1 h2).2 (by rw [P656.boundary_length, k3]) (by split_ifs <;> omega)).mono (by omega)
    exact P656.trace_child_injective _ (List.mem_of_getElem? (by simpa [mosaicTrace, hc] using h2))
  · rw [h9]; exact ⟨true, step_nil.mono (Nat.zero_le _)⟩

/-- **Interfaces of a request which works on n.** -/
theorem work_fol (D : Draft ch P m x) {r : MosaicRequest} (hi : (requests ch)[i]? = some r) (hc : ¬ IsCentral r) (ht : ∀ a, r ≠ .terminal a .start)
    (H : Placed K x r.address E) (b : Bool) (k : ℕ) : ∃ up, Fol (2 * K + 12) E (Step up (chartInterface x P ch.key.requests m (i, b, k))) := by
  by_cases hf : ∃ a, r = .fresh a
  · obtain ⟨a, rfl⟩ := hf
    rw [P1648.port_read hi]
    refine ⟨true, ?_⟩
    cases b <;> simpa [MosaicPiece.outputs, MosaicPiece.inputs, P865.request_eq] using step_nil.mono (Nat.zero_le _)
  have h0 := P1981.trace_req D hi hc (fun a h => hf ⟨a, h⟩) ht
  obtain ⟨c, hcl⟩ := caller D (P1981.mem_of hi)
  have val : ∀ {l z}, mosaicState x r.address l = some z → z.Valid := fun h => valid_state hcl h0 h
  have jump : r.isJump = true → ∀ {F} (k : ℕ), (∀ (z : PeelState (ST1.representative x.2.1.1.1)) (e : PeelEvent (ST1.representative x.2.1.1.1)),
      (readMosaicPiece x P (requests ch) m i r).before = some z → (readMosaicPiece x P (requests ch) m i r).events = [e] →
        ∀ v i, (v, i) ∈ F → ∃ i', (v, i') ∈ ((z.freshSides (e.after.disk.boundary ++ e.child.boundary))[k]?).getD []) →
      ∃ up, Fol (2 * K + 12) E (Step up F) := by
    intro hj F k h
    obtain ⟨z, e, h1, h2, h3, h4⟩ := jump_before hi hj (P1981.legal D hi)
    refine ⟨true, (step_none fun v hv i hvi => ?_).mono (Nat.zero_le _)⟩
    obtain ⟨i', h5⟩ := h z e h3 h4 v i hvi
    exact fresh_none (val h1) (fun v hv hv' => List.mem_append.2 ((H.jump h1 h2).1 v hv hv')) hv h5
  cases r with
  | fresh a => exact (hf ⟨a, rfl⟩).elim
  | central t u => exact (hc ⟨t, u, rfl⟩).elim
  | sweep a t u =>
    rw [P1648.port_read hi]
    have h1 := (P1981.legal D hi).2.1
    have h2 := (P1981.legal D hi).2.2.1
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp h1
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h2
    have hz' : mosaicState x a _ = some z := hz
    have hw' : mosaicState x a _ = some w := hw
    cases b
    · obtain ⟨up, h⟩ := fresh_fol (val hz') (H.state hz') (H.state hw') k
      refine ⟨up, ?_⟩
      simp only [Bool.false_eq_true, ite_false, MosaicPiece.inputs, P865.request_eq]
      rw [hz, hw]
      exact h.mono (by omega)
    · obtain ⟨up, h⟩ := fresh_fol (val hw') (H.state hw') (H.state hz') k
      refine ⟨up, ?_⟩
      simp only [ite_true, MosaicPiece.outputs, P865.request_eq]
      rw [hz, hw]
      exact h.mono (by omega)
  | bridge a ε =>
    rw [P1648.port_read hi]
    cases b
    · refine jump rfl k fun z e hz he v j hv => ?_
      simp only [Bool.false_eq_true, ite_false, MosaicPiece.inputs, P865.request_eq] at hv
      rw [hz, he] at hv
      simp only [List.head?_cons, List.getElem?_map] at hv
      cases h : (z.freshSides (e.after.disk.boundary ++ e.child.boundary))[k]? with
      | none => rw [h] at hv; simp at hv
      | some L =>
        rw [h] at hv
        simp only [Option.map_some, Option.getD_some, List.mem_map, Prod.mk.injEq] at hv
        obtain ⟨⟨v', j'⟩, h1, rfl, -⟩ := hv
        exact ⟨j', h1⟩
    · refine ⟨true, ?_⟩
      simpa [MosaicPiece.outputs, P865.request_eq] using step_nil.mono (Nat.zero_le _)
  | face a ε =>
    cases b
    · rw [P1648.port_read hi]
      refine jump rfl k fun z e hz he v j hv => ⟨j, ?_⟩
      simp only [Bool.false_eq_true, ite_false, MosaicPiece.inputs, P865.request_eq] at hv
      rw [hz, he] at hv
      simp only [List.head?_cons] at hv
      split_ifs at hv
      · exact hv
      · simp at hv
    · exact ring_fol D hi rfl H k
  | chunk a ε t u =>
    cases b
    · rw [P1648.port_read hi]
      refine jump rfl k fun z e hz he v j hv => ⟨j, ?_⟩
      simp only [Bool.false_eq_true, ite_false, MosaicPiece.inputs, P865.request_eq] at hv
      rw [hz, he] at hv
      simp only [List.head?_cons] at hv
      split_ifs at hv
      · exact hv
      · simp at hv
    · exact ring_fol D hi rfl H k
  | terminal a t =>
    rw [P1648.port_read hi]
    cases b
    swap
    · refine ⟨true, ?_⟩
      simpa [MosaicPiece.outputs, P865.request_eq] using step_nil.mono (Nat.zero_le _)
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (P1981.legal D hi).2.2.1
    have hw' : mosaicState x a _ = some w := hw
    have vw := val hw'
    have hF := H.state hw'
    simp only [Bool.false_eq_true, ite_false, MosaicPiece.inputs, P865.request_eq]
    rw [hw]
    dsimp only
    split_ifs
    · rcases k with _ | k
      · exact ⟨true, (hF.steps zip_step fun v _ i hi => List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 hi)).mono (by omega)⟩
      · exact ⟨true, by simpa using step_nil.mono (Nat.zero_le _)⟩
    · rcases k with _ | _ | k
      · exact ⟨true, (hF.steps (way_step vw) fun v _ i hi => way_mem vw hi).mono (by omega)⟩
      · exact ⟨_, (hF.steps (side_step vw .right) fun v _ i hi => sideLabels_mem vw hi).mono (by omega)⟩
      · exact ⟨true, by simpa using step_nil.mono (Nat.zero_le _)⟩

end CriticalFK.P2018
