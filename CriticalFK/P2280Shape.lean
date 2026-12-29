import CriticalFK.P2280List
import CriticalFK.P2280Open
import CriticalFK.P2247Bridge

/-! P2280: the shape of a bridge in one scene: the frontier is cut at the two labels p, q (`shape`), the input ports show the active one on both sides and the partner on one side, and p, q are the two sides of one edge. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2280
open I01 S03 S08 P1856 P2051 P2052 P2129 P2246
open P865 (request_eq)

theorem take_split {L : List ℕ} {j : ℕ} {r w : ℕ} (h : j + 2 ≤ L.length) (hr : L[L.length - j - 1]? = some r) (hw : L[L.length - j - 2]? = some w) :
    L = L.take (L.length - j - 2) ++ ([w] ++ ([r] ++ L.drop (L.length - j))) := by
  conv_lhs => rw [← List.take_append_drop (L.length - j - 2) L]
  congr 1
  obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 hr
  obtain ⟨h3, h4⟩ := List.getElem?_eq_some_iff.1 hw
  rw [List.drop_eq_getElem_cons h3, h4, show L.length - j - 2 + 1 = L.length - j - 1 by omega, List.drop_eq_getElem_cons h1, h2, show L.length - j - 1 + 1 = L.length - j by omega]
  rfl

/-- The bridge s j at a state: the rim is cut. p is the partner if it stands on the right, else the active slot. -/
theorem event_cut {x : PalmSample} {z : PeelState (mp x)} {e : PeelEvent (mp x)} (hv : IsPeelEvent x.2.1 z e) {s j} (hs : e.step = .bridge s j) (hj : 0 < j) :
    ∃ r, r ∈ z.frame.sideList s ∧ Cut z.disk.boundary e.after.disk.boundary e.child.boundary (if s = .left then z.frame.active else r) (if s = .left then r else z.frame.active) := by
  obtain ⟨h1, -, h3, h4⟩ := P1649.bridge_frame hv hs
  have hb := P799.bridgeBoundaries_of _ x.2.1 z e hv s j hs
  obtain ⟨-, -, m, hm⟩ := hv.1
  obtain ⟨-, -, m', hm'⟩ := hv.2.1
  rw [P656.slots_reverse] at hm hm'
  set L := z.frame.sideList s with hL
  obtain ⟨r, hr⟩ : ∃ r, L[L.length - j - 1]? = some r := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have hsp := take_split h1 hr h4
  have hl : e.after.frame.sideList s = L.take (L.length - j - 2) := by
    obtain ⟨-, h, -⟩ := P2128.bridge_stk (k := _) (x := x.2.1) hv hs
    unfold P2128.stk at h
    rw [List.drop_succ_cons, ← hL] at h
    have h' := congrArg (fun l => l.tail.reverse) h
    simp only [List.tail_cons, List.reverse_reverse, List.tail_drop] at h'
    rw [h', List.reverse_drop, List.reverse_reverse, List.length_reverse]; congr 1
  have ht : e.after.frame.target = z.frame.target := by
    rcases e with ⟨st, ins, C, W⟩
    dsimp only at hs; subst hs
    have h4 := hv.2.2.1
    have h5 := hv.2.2.2.2
    cases ins with
    | face => exact h5.elim
    | bridge s' j' p =>
      obtain ⟨rfl, rfl, -⟩ := h5
      change bridgeSlots _ _ _ _ = _ at h4
      rw [P160.bridge_eq] at h4
      split_ifs at h4
      obtain ⟨d, -, h4⟩ := Option.bind_eq_some_iff.1 h4
      obtain ⟨a, h6, h4⟩ := Option.bind_eq_some_iff.1 h4
      split_ifs at h4
      have h4 := Option.some.inj h4
      dsimp only at h4 ⊢
      rw [← h4]; cases s <;> rfl
  have hne : L.drop (L.length - j) ≠ [] := by
    intro h; have := congrArg List.length h; rw [List.length_drop, List.length_nil] at this; omega
  refine ⟨r, List.mem_of_getElem? hr, P656.boundary_nodup _ hv.1.1, ?_, ?_⟩
  · rw [hb]; unfold P799.bridgeList
    cases s <;> simpa using hne
  rw [ht] at hm'
  cases s with
  | right =>
    have g := h3 .left (by simp)
    simp only [SlotFrame.sideList] at g hl hL
    refine ⟨L.take (L.length - j - 2) ++ [e.after.frame.active], z.frame.left.reverse ++ [z.frame.target], m, m', by simp, by simp, ?_, ?_⟩
    · rw [← hm, ← hL, hb]; unfold P799.bridgeList
      simp only [SlotFrame.sideList, ← hL]
      conv_lhs => rw [hsp]
      simp
    · rw [← hm', hl, g]; simp
  | left =>
    have g := h3 .right (by simp)
    simp only [SlotFrame.sideList] at g hl hL
    obtain ⟨n, hn⟩ : ∃ n, (z.frame.right ++ [z.frame.active] ++ z.frame.left.reverse ++ [z.frame.target]).rotate n =
        [z.frame.target] ++ (z.frame.right ++ [z.frame.active] ++ z.frame.left.reverse) := ⟨_, List.rotate_append_length_eq _ _⟩
    obtain ⟨n', hn'⟩ : ∃ n, (z.frame.right ++ [e.after.frame.active] ++ (L.take (L.length - j - 2)).reverse ++ [z.frame.target]).rotate n =
        [z.frame.target] ++ (z.frame.right ++ [e.after.frame.active] ++ (L.take (L.length - j - 2)).reverse) := ⟨_, List.rotate_append_length_eq _ _⟩
    refine ⟨[z.frame.target] ++ z.frame.right, [e.after.frame.active] ++ (L.take (L.length - j - 2)).reverse, m + n, m' + n', by simp, by simp, ?_, ?_⟩
    · rw [← List.rotate_rotate, ← hm, hn, ← hL, hb]; unfold P799.bridgeList
      simp only [SlotFrame.sideList, ← hL]
      conv_lhs => rw [hsp]
      simp
    · rw [← List.rotate_rotate, ← hm', hl, g, hn']; simp

variable {S : Scene}

/-- What a bridge E does: p, X, q on the frontier, the survivor, the child, and the ports: `act` is the active slot, `par` its partner on the side σ. -/
structure Shape (S : Scene) (E : ℕ) (σ : F14.Side) (p q : ℕ) : Prop where
  cut : Cut (front S E) (rear S E false) (rear S E true) p q
  ports : ∀ y v, (∃ n, (v,n) ∈ port S E false y) ↔ (y = 0 ∨ y = 1) ∧ (v = (if σ = .left then p else q) ∨ (v = (if σ = .left then q else p) ∧ P1793.sd y = σ))
  loc : ∃ D : EmbeddedDisk S.map, P659.Located D ∧ front S E = D.boundary
  edge : ∃ A : TutteSide S.map, (p = sideNumber A ∧ q = sideNumber (tutteFlip S.map A)) ∨ (q = sideNumber A ∧ p = sideNumber (tutteFlip S.map A))

theorem shape (hF : S.Fit) {E : ℕ} (hE : Bridge S E) : ∃ σ p q, Shape S E σ p q := by
  obtain ⟨a, ε, hr⟩ := hE
  obtain ⟨i, H⟩ := num_of_request hr
  have hV := (adm hF).valid i _ H.2
  obtain ⟨z, e, j1, j2, j3, j4⟩ := P865.jump_before H.2 rfl hV
  obtain ⟨e', s, j, h1, hs, hj, -⟩ := P865.bridge_kind hV
  obtain rfl : e = e' := by simpa using j4.symm.trans h1
  obtain ⟨c, hc⟩ := P1118.caller_of_state j1
  obtain ⟨z', hz', hv, -, -, -⟩ := P872.step_data hc j2
  cases j1.symm.trans hz'
  have ha : (pc S i (.bridge a ε)).after = some e.after := by
    have h2 := hV
    cases hm : mosaicJump S.real.sample a S.real.scale ε false (S.real.marks.2[i]?.getD 0) with
    | none => simp [readMosaicPiece, MosaicRequest.address, hm, MosaicPiece.Valid] at h2
    | some je =>
      simp only [readMosaicPiece, MosaicRequest.address, hm, List.cons.injEq, and_true] at j4 ⊢
      rw [j4]
  have f0 : front S E = z.disk.boundary := by unfold front; rw [H.piece]; simp only [Option.bind_some, request_eq, j3, Option.map_some, Option.getD_some]
  have f1 : rear S E false = e.after.disk.boundary := by unfold rear; rw [H.piece]; simp [request_eq, ha]
  have f2 : rear S E true = e.child.boundary := by unfold rear; rw [H.piece]; simp [request_eq, j4]
  obtain ⟨r, hr, C⟩ := event_cut hv hs hj
  have G := C.gone
  have hin : (pc S i (.bridge a ε)).inputs = (z.freshSides (e.after.disk.boundary ++ e.child.boundary)).map fun l => l.map fun a => (a.1, 0) := by
    unfold MosaicPiece.inputs
    rw [request_eq, show (pc S i _).before = _ from j3, show (pc S i _).events = _ from j4]; rfl
  have hp : ∀ y v, (∃ n, (v,n) ∈ port S E false y) ↔ (y = 0 ∨ y = 1) ∧ (∃ d, (v,d) ∈ sideLabels z.frame (P1793.sd y)) ∧ v ∉ e.after.disk.boundary ++ e.child.boundary := by
    intro y v
    rw [H.ports, ite_eq_right (by simp), hin, List.getElem?_map]
    have : (∃ d, (v,d) ∈ ((z.freshSides (e.after.disk.boundary ++ e.child.boundary))[y]?).getD []) ↔ (y = 0 ∨ y = 1) ∧ (∃ d, (v,d) ∈ sideLabels z.frame (P1793.sd y)) ∧ v ∉ e.after.disk.boundary ++ e.child.boundary := by
      simp only [fresh_iff]
      exact ⟨fun ⟨d, h1, h2, h3⟩ => ⟨h1, ⟨d, h2⟩, h3⟩, fun ⟨h1, ⟨d, h2⟩, h3⟩ => ⟨d, h1, h2, h3⟩⟩
    rw [← this]
    cases (z.freshSides (e.after.disk.boundary ++ e.child.boundary))[y]? <;> simp
  have hpq : z.frame.active = (if s = .left then (if s = .left then z.frame.active else r) else (if s = .left then r else z.frame.active)) ∧
      r = (if s = .left then (if s = .left then r else z.frame.active) else (if s = .left then z.frame.active else r)) := by cases s <;> simp
  have hN := hv.1.2.1
  have ports : ∀ y v, (∃ n, (v,n) ∈ port S E false y) ↔ (y = 0 ∨ y = 1) ∧ (v = z.frame.active ∨ (v = r ∧ P1793.sd y = s)) := by
    intro y v
    rw [hp]
    refine and_congr_right fun _ => ⟨fun ⟨⟨d, h⟩, h'⟩ => ?_, ?_⟩
    · rw [List.mem_append, not_or] at h'
      have hm : v ∈ z.disk.boundary := by
        refine (P1649.mem_boundary hv.1).2 ?_
        rcases P1649.mem_sideLabels.1 h with ⟨-, h⟩ | ⟨g, -, h⟩
        · exact .inl h
        · exact .inr (.inr ⟨_, _, h⟩)
      have hv' : v = z.frame.active ∨ v = r := by
        rcases C.mem.1 hm with h | h | h | h
        · exact absurd h h'.1
        · exact absurd h h'.2
        all_goals (cases s <;> simp at h <;> simp [h])
      refine hv'.imp id fun e => ⟨e, ?_⟩
      subst e
      rcases P1649.mem_sideLabels.1 h with ⟨-, h⟩ | ⟨g, -, h⟩
      · obtain ⟨g, hg⟩ := List.mem_iff_getElem?.1 hr
        exact absurd h (P1649.active_side hN hg)
      · by_contra hne
        have h7 := List.mem_of_getElem? h
        have hN' := hN
        simp only [SlotFrame.Valid, SlotFrame.slots, List.nodup_cons, List.nodup_append] at hN'
        have key : ∀ u ∈ z.frame.left, u ∈ z.frame.right → False := fun u h1 h2 => hN'.2.2.2 u (List.mem_append_left _ h1) u (List.mem_reverse.2 h2) rfl
        revert h7 hne hr
        cases s <;> cases P1793.sd y <;> simp only [SlotFrame.sideList, not_true_eq_false, false_imp_iff, imp_true_iff]
        · exact fun a _ b => key _ a b
        · exact fun a _ b => key _ b a
    · rintro (rfl | ⟨rfl, h⟩)
      · refine ⟨⟨0, P1649.mem_sideLabels.2 (.inl ⟨rfl, rfl⟩)⟩, ?_⟩
        rw [List.mem_append, not_or]
        cases s <;> simp at G <;> tauto
      · rw [h]
        obtain ⟨g, hg⟩ := List.mem_iff_getElem?.1 hr
        refine ⟨⟨_, P1649.mem_sideLabels.2 (.inr ⟨g, Nat.add_sub_cancel' (List.getElem?_eq_some_iff.1 hg).1.le, hg⟩)⟩, ?_⟩
        rw [List.mem_append, not_or]
        cases s <;> simp at G <;> tauto
  refine ⟨s, _, _, ⟨by rw [f0, f1, f2]; exact C, fun y v => ?_, ⟨z.disk, state_located hF j1, f0⟩, ?_⟩⟩
  · rw [← hpq.1, ← hpq.2]; exact ports y v
  · obtain ⟨A, hA⟩ := P2247.bridge_in hF H
    have b1 : z.frame.active = sideNumber A ∨ z.frame.active = sideNumber (tutteFlip S.map A) := by
      obtain ⟨n, h⟩ := (ports 0 z.frame.active).2 ⟨.inl rfl, .inl rfl⟩; exact (hA _ _ _ h).2
    have b2 : r = sideNumber A ∨ r = sideNumber (tutteFlip S.map A) := by
      obtain ⟨y, hy, hy'⟩ : ∃ y, (y = 0 ∨ y = 1) ∧ P1793.sd y = s := by cases s; exacts [⟨0, .inl rfl, rfl⟩, ⟨1, .inr rfl, rfl⟩]
      obtain ⟨n, h⟩ := (ports y r).2 ⟨hy, .inr ⟨rfl, hy'⟩⟩; exact (hA _ _ _ h).2
    have b3 : z.frame.active ≠ r := by
      obtain ⟨g, hg⟩ := List.mem_iff_getElem?.1 hr
      exact (P1649.active_side hN hg).symm
    refine ⟨A, ?_⟩
    rcases b1 with b1 | b1 <;> rcases b2 with b2 | b2
    · exact absurd (b1.trans b2.symm) b3
    · cases s <;> simp [b1, b2]
    · cases s <;> simp [b1, b2]
    · exact absurd (b1.trans b2.symm) b3
end CriticalFK.P2280
