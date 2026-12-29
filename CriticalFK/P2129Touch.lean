import CriticalFK.P2129Open
import CriticalFK.P1694Slots
import CriticalFK.P1291Entry
import CriticalFK.P1285Lines

/-! P2129: triangles at consecutive slots have a common corner (`touch_of`), and the rim of a terminal disk is left side, target, right side backwards (`rim_of`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2129
open I01 S03 S08 P1856 P2051 P872 P873 P2045 P2138
open P865 (Adm request_eq isRing)

section scene
variable {S : Scene}

/-- Two labels have triangles with a common corner. -/
def Touch (S : Scene) (v v' : ℕ) : Prop := ∃ t u : Fl S, label S t = v ∧ label S u = v' ∧ (S.tile t ∩ S.tile u).Nonempty

theorem Touch.symm {v v'} (h : Touch S v v') : Touch S v' v := by
  obtain ⟨t, u, h1, h2, h3⟩ := h; exact ⟨u, t, h2, h1, inter_comm _ _ ▸ h3⟩

theorem corner_tile (q : TutteTriangle S.map) : (∃ t : Fl S, label S t = sideNumber (M := S.map) (.inr q) ∧ S.real.placement (sideOrigin S.map (.inr q)) ∈ S.tile t) ∧
    ∃ t : Fl S, label S t = sideNumber (M := S.map) (.inr q) ∧ S.real.placement (sideOrigin S.map (tutteFlip S.map (.inr q))) ∈ S.tile t := by
  have h : triangleOf S.map (triangleFlag S.map q) = q := P70.triangleOf_triangleFlag S.map q
  refine ⟨⟨seam S.map (triangleFlag S.map q), ?_, ?_⟩, triangleFlag S.map q, ?_, ?_⟩
  · unfold label; rw [P70.triangleOf_seam, h]
  · exact ⟨_, ⟨_, rfl⟩, congrArg _ (P1285.base_start S.map q).symm⟩
  · unfold label; rw [h]
  · exact ⟨_, ⟨_, rfl⟩, congrArg _ (P1285.base_end S.map q).symm⟩

/-- Cyclically consecutive entries of a rim. -/
theorem disk_touch {D : EmbeddedDisk S.map} (hD : P659.Located D) {i v v'} (h : D.boundary[i]? = some v) (h' : D.boundary[(i+1) % D.boundary.length]? = some v') : Touch S v v' := by
  have hx := P1118.located_exact hD
  have hi : i < D.filling.1 := by rw [← P656.boundary_length]; exact (List.getElem?_eq_some_iff.1 h).1
  obtain ⟨a, ha⟩ := P487.bd_exists D.filling.2 (by omega) i
  have hb := P487.bd_next D.filling.2 ha
  rw [← P160.boundary_mod] at hb
  rw [P656.boundary_length] at h'
  have e1 := Option.some.inj (h.symm.trans (P656.boundary_get_eq D hi ha))
  have e2 := Option.some.inj (h'.symm.trans (P656.boundary_get_eq D (Nat.mod_lt _ (by omega)) hb))
  have hv := hD.vertex.next a
  rw [hx.1] at hv
  have inr : ∀ {j d}, boundaryDart D.filling.2 j = some d → ∃ q, D.dart d = .inr q := fun {j d} hj => by
    cases hd : D.dart d with
    | inl t => exact absurd hj (crossed_off ((hx.2.1 d).2 ⟨t, hd⟩) j)
    | inr q => exact ⟨q, rfl⟩
  obtain ⟨q, hq⟩ := inr ha
  obtain ⟨q', hq'⟩ := inr hb
  rw [hq] at hv e1
  rw [hq'] at hv e2
  obtain ⟨-, t, h1, h2⟩ := corner_tile (S := S) q
  obtain ⟨⟨u, h3, h4⟩, -⟩ := corner_tile (S := S) q'
  exact ⟨t, u, h1.trans e1.symm, h3.trans e2.symm, _, h2, hv ▸ h4⟩

theorem rot_touch {D : EmbeddedDisk S.map} (hD : P659.Located D) {r i v v'} (h : (D.boundary.rotate r)[i]? = some v) (h' : (D.boundary.rotate r)[i+1]? = some v') : Touch S v v' := by
  have h1 := (List.getElem?_eq_some_iff.1 h).1
  have h2 := (List.getElem?_eq_some_iff.1 h').1
  rw [List.length_rotate] at h1 h2
  rw [List.getElem?_rotate h1] at h
  rw [List.getElem?_rotate h2] at h'
  refine disk_touch hD h ?_
  rw [Nat.mod_add_mod, show i + r + 1 = i + 1 + r by omega]
  exact h'

theorem state_located (hF : S.Fit) {n l z} (h : mosaicState S.real.sample n l = some z) : P659.Located z.disk := (P1291.state_good hF.1.2 h).1

/-- **`Facts.touch`.** -/
theorem touch_of (hF : S.Fit) (k y b : ℕ) (t u : Fl S) (h : Slot S k y b (label S t)) (h' : Slot S k y (b+1) (label S u)) :
    ∃ t' u' : Fl S, label S t' = label S t ∧ label S u' = label S u ∧ (S.tile t' ∩ S.tile u').Nonempty := by
  change Touch S _ _
  obtain ⟨i, r, H, ⟨n, c, d, rfl⟩ | ⟨n, c, rfl⟩⟩ := num_of_slot h
  · obtain ⟨z, w, W⟩ := H.swept hF
    rw [H.slot_sweep, W.inp] at h h'
    have hl := state_located hF W.before
    obtain ⟨r, hr⟩ := (W.alive.valid W.before).2.2
    rw [P656.slots_reverse] at hr
    have h1 := List.mem_zipIdx_iff_getElem?.1 h.2.1
    have h2 := List.mem_zipIdx_iff_getElem?.1 h'.2.1
    dsimp only at h1 h2
    cases hs : P1793.sd y with
    | left =>
      simp only [hs, SlotFrame.sideList] at h1 h2
      have key : ∀ {j v}, (z.frame.active :: z.frame.left.reverse)[j]? = some v → (z.disk.boundary.rotate r)[z.frame.right.length + j]? = some v := fun {j v} hj => by
        have hj' := (List.getElem?_eq_some_iff.1 hj).1
        rw [← hr, show z.frame.right ++ [z.frame.active] ++ z.frame.left.reverse ++ [z.frame.target] =
          z.frame.right ++ ((z.frame.active :: z.frame.left.reverse) ++ [z.frame.target]) by simp,
          List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_append_left hj']
        exact hj
      have k2 := key h2
      rw [← Nat.add_assoc] at k2
      exact rot_touch hl (key h1) k2
    | right =>
      simp only [hs, SlotFrame.sideList] at h1 h2
      have key : ∀ {j v}, (z.frame.active :: z.frame.right.reverse)[j]? = some v → j ≤ z.frame.right.length ∧
          (z.disk.boundary.rotate r)[z.frame.right.length - j]? = some v := fun {j v} hj => by
        have hj' := (List.getElem?_eq_some_iff.1 hj).1
        rw [List.length_cons, List.length_reverse] at hj'
        refine ⟨by omega, ?_⟩
        rw [← hr, show z.frame.right ++ [z.frame.active] ++ z.frame.left.reverse ++ [z.frame.target] =
          (z.frame.right ++ [z.frame.active]) ++ (z.frame.left.reverse ++ [z.frame.target]) by simp,
          List.getElem?_append_left (by simp), ← hj, show z.frame.active :: z.frame.right.reverse = (z.frame.right ++ [z.frame.active]).reverse by simp,
          List.getElem?_reverse (by simpa using hj')]
        congr 1; simp
      obtain ⟨a1, a2⟩ := key h2
      have a3 := (key h1).2
      rw [show z.frame.right.length - b = z.frame.right.length - (b+1) + 1 by omega] at a3
      exact (rot_touch hl a2 a3).symm
  · obtain ⟨D, hD, f, -⟩ := H.term hF
    rw [H.slot_term hD] at h h'
    have hl : P659.Located D := by
      have hV := (adm hF).valid i _ H.2
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 hV.2.2.1
      obtain ⟨z', hz', hD'⟩ := Option.map_eq_some_iff.1 hD
      have h3 : mosaicState S.real.sample n (pc S i (.terminal n c)).last = some z' := hz'
      have h4 := P1291.state_good hF.1.2 h3
      split_ifs at hD' with h0
      · exact hD' ▸ h4.1
      · exact hD' ▸ (P1291.rerootAt_located h4.1 h4.2 _).1
    exact rot_touch (r := 0) hl (by rw [List.rotate_zero]; exact h.2) (by rw [List.rotate_zero]; exact h'.2)

/-- **`Held.rim`.** -/
theorem rim_of (hF : S.Fit) (k y b v : ℕ) (a : S12.Address) (t : MosaicTime) (h : Slot S k y b v) (hq : request S k = some (.terminal a t)) :
    ∃ p D, S.piece k = some p ∧ p.terminalDisk = some D ∧ ((v,b) ∈ port S k false 0 ∨ ∃ m, (v,m) ∈ port S k false 1 ∧ b + m = D.1) := by
  obtain ⟨i, H⟩ := num_of_request hq
  obtain ⟨D, hD, f, -⟩ := H.term hF
  rw [H.slot_term hD] at h
  refine ⟨_, D.filling, H.piece, by unfold MosaicPiece.terminalDisk; rw [hD]; rfl, ?_⟩
  rw [H.ports, H.ports]
  obtain ⟨z, hz, hD'⟩ := Option.map_eq_some_iff.1 hD
  have hz' : mosaicState S.real.sample a (pc S i (.terminal a t)).last = some z := hz
  rw [request_eq] at hD'
  by_cases h0 : (pc S i (.terminal a t)).last = 0 ∧ ((mosaicCaller S.real.sample (MosaicRequest.terminal a t).address).map (·.fresh)).getD false = true
  · rw [ite_eq_left h0] at hD'
    have : (pc S i (.terminal a t)).inputs = [z.disk.boundary.zipIdx] := by simp only [MosaicPiece.inputs, request_eq, hz]; exact ite_eq_left h0
    rw [this]
    refine .inl (List.mem_zipIdx_iff_getElem?.2 ?_)
    rw [hD']; exact h.2
  rw [ite_eq_right h0] at hD'
  have : (pc S i (.terminal a t)).inputs = [(z.frame.active :: z.frame.left.reverse ++ [z.frame.target]).zipIdx, sideLabels z.frame .right] := by
    simp only [MosaicPiece.inputs, request_eq, hz]; exact ite_eq_right h0
  rw [this]
  obtain ⟨c, hc⟩ := P1118.caller_of_state hz'
  have h1 := h.2
  cases ht : c.target S.real.sample.2.1 with
  | some u =>
    have hv := (P1694.state_frame hc hz' ht).1
    obtain ⟨h2, -⟩ := P1694.pointed_rim hv
    rw [hD'] at h2
    have hl : D.filling.1 = z.frame.left.length + 2 + z.frame.right.length := by
      rw [← P656.boundary_length, h2]; simp [P656.frameRim]; omega
    rw [h2, show P656.frameRim z.frame = (z.frame.active :: z.frame.left.reverse ++ [z.frame.target]) ++ z.frame.right by simp [P656.frameRim]] at h1
    by_cases hb : b < (z.frame.active :: z.frame.left.reverse ++ [z.frame.target]).length
    · rw [List.getElem?_append_left hb] at h1
      exact .inl (List.mem_zipIdx_iff_getElem?.2 h1)
    · rw [List.getElem?_append_right (by omega)] at h1
      have h3 := (List.getElem?_eq_some_iff.1 h1).1
      simp only [List.length_append, List.length_cons, List.length_reverse, List.length_nil] at hb h1 h3
      refine .inr ⟨z.frame.right.length - (b - (z.frame.left.length + 2)), P1649.mem_sideLabels.2 (.inr ⟨b - (z.frame.left.length + 2), ?_, h1⟩), by omega⟩
      simp only [SlotFrame.sideList]; omega
  | none =>
    have he : mosaicTrace S.real.sample a = [] := by rw [P874.requestTrace_eq hc]; unfold callerTrace; rw [ht]
    have hl : (pc S i (.terminal a t)).last = 0 := by
      have := P1374.state_length (by rw [hz']; rfl : (mosaicState S.real.sample a (pc S i (.terminal a t)).last).isSome)
      rw [he] at this; simpa using this
    rw [hl, P874.requestState_zero hc] at hz'
    obtain rfl := Option.some.inj hz'
    have hv := P1647.mosaic_valid hc
    have hB := P656.boundary_nodup _ hv.1
    have hb : 0 < c.disk.boundary.length := by
      rcases Nat.eq_zero_or_pos c.disk.boundary.length with h3 | h3
      · exfalso
        have h4 := (List.getElem?_eq_some_iff.1 h1).1
        rw [← hD'] at h4
        change b < (c.disk.rerootAt _).boundary.length at h4
        have h5 : (c.disk.rerootAt (c.disk.boundary.idxOf (P874.start S.real.sample c).frame.active)).filling.1 = c.disk.filling.1 := by
          unfold EmbeddedDisk.rerootAt; split <;> rfl
        rw [P656.boundary_length] at h4 h3
        have := h4.trans_eq h5
        omega
      · exact h3
    have hs : c.sourceIndex < c.disk.boundary.length := by
      rw [P656.boundary_length] at hb ⊢
      exact hv.2.2.resolve_right (by omega)
    have ha : c.disk.boundary.idxOf c.active = c.sourceIndex := by
      unfold FanCaller.active
      rw [List.getElem?_eq_getElem hs, Option.getD_some]; exact hB.idxOf_getElem _ hs
    have hf : (P874.start S.real.sample c).frame = frameAt c.disk.boundary c.sourceIndex c.sourceIndex := by
      change frameAt _ _ (c.disk.boundary.idxOf ((c.target S.real.sample.2.1).getD c.active)) = _
      rw [ht, Option.getD_none, ha]
    set B := c.disk.boundary
    have hr : 0 < (B.rotate c.sourceIndex).length := by rw [List.length_rotate]; exact hb
    have hf' : (P874.start S.real.sample c).frame = ⟨(B.rotate c.sourceIndex)[0], (B.rotate c.sourceIndex)[0], ((B.rotate c.sourceIndex).drop 1).reverse, []⟩ := by
      rw [hf]; unfold frameAt
      simp only [Nat.mod_eq_of_lt hs, Nat.add_sub_cancel_left, Nat.mod_self, List.getElem?_eq_getElem hr, Option.getD_some, List.take_zero, List.drop_nil]
    have hx : (B.rotate c.sourceIndex) = (B.rotate c.sourceIndex)[0] :: (B.rotate c.sourceIndex).drop 1 := by
      conv_lhs => rw [← List.drop_zero (l := B.rotate c.sourceIndex), List.drop_eq_getElem_cons hr]
    have hact : B.idxOf (P874.start S.real.sample c).frame.active = c.sourceIndex := by
      rw [hf']; dsimp only
      rw [List.getElem_rotate]
      simp only [Nat.zero_add, Nat.mod_eq_of_lt hs]
      exact hB.idxOf_getElem _ hs
    obtain ⟨E, r, e1, e2⟩ := P1291.rerootAt_root c.disk (i := c.sourceIndex) (by rw [← P656.boundary_length]; exact hs)
    have hbd : D.boundary = B.rotate c.sourceIndex := by
      rw [← hD']
      change (c.disk.rerootAt (B.idxOf (P874.start S.real.sample c).frame.active)).boundary = _
      rw [hact, e1, P656.atRoot_boundary _ e2]
    refine .inl (List.mem_zipIdx_iff_getElem?.2 ?_)
    rw [hf']
    dsimp only
    rw [List.reverse_reverse, List.cons_append, ← List.cons_append, ← hx, List.getElem?_append_left (by rw [← hbd]; exact (List.getElem?_eq_some_iff.1 h1).1), ← hbd]
    exact h1
end scene
end CriticalFK.P2129
