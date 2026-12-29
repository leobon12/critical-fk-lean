import CriticalFK.P2247Input
import CriticalFK.P2128Bridge

/-! P2247: the inputs of a bridge are the two sides of the active edge (`bridge_in`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2247
open I01 S03 P1856 P2051 P2129
open P865 (request_eq isRing jump_before ring_jump)
variable {S : Scene}

/-- **The inputs of a bridge**: the two sides of the active edge, at the position 0. -/
theorem bridge_in (hF : S.Fit) {k i a ε} (H : Num S k i (.bridge a ε)) : ∃ A : TutteSide S.map, ∀ y v q, (v,q) ∈ port S k false y → q = 0 ∧ (v = sideNumber A ∨ v = sideNumber (tutteFlip S.map A)) := by
  have hV := (adm hF).valid i _ H.2
  obtain ⟨z, e, j1, j2, j3, j4⟩ := jump_before H.2 rfl hV
  obtain ⟨e', s, j, h1, hs, -, -⟩ := P865.bridge_kind hV
  obtain rfl : e = e' := by simpa using j4.symm.trans h1
  obtain ⟨c, hc⟩ := P1118.caller_of_state j1
  obtain ⟨z', hz', hv, -, -, -⟩ := P872.step_data hc j2
  cases j1.symm.trans hz'
  have G : P2128.Go S.real.sample.2.1 z e := ⟨(P1291.state_good hF.1.2 j1).1, hv⟩
  obtain ⟨p, p1, -⟩ := P1685.gone hv
  obtain ⟨A, b1, b2, b3, b4⟩ := P2128.bridge_slot G hs
  have act : sideNumber A = z.frame.active := (Option.some.inj b1).symm
  have off {D : EmbeddedDisk S.map} (h : tutteFlip S.map A ∉ range D.dart) : sideNumber (tutteFlip S.map A) ∉ D.boundary := fun h' => by
    obtain ⟨d, -, h5⟩ := P1312.mem_boundary.1 h'
    exact h ⟨d, P656.sideNumber_injective h5⟩
  have hp : sideNumber (tutteFlip S.map A) = p := by
    refine (p1 _ ?_ (off b4) (off fun h => ?_)).resolve_left fun h => P70.tutteFlip_ne S.map A (P656.sideNumber_injective (h.trans act.symm))
    · exact (⟨G.loc, hv.1⟩ : P2128.Good z).stk_mem b2
    · exact G.split.slot _ (.inl ((P2128.range_flip G.child.toPlaced).1 h)) act
  refine ⟨A, fun y v q h => ?_⟩
  have hin : (pc S i (.bridge a ε)).inputs = (z.freshSides (e.after.disk.boundary ++ e.child.boundary)).map fun l => l.map fun a => (a.1, 0) := by
    unfold MosaicPiece.inputs
    rw [request_eq, show (pc S i _).before = _ from j3, show (pc S i _).events = _ from j4]; rfl
  rw [H.ports, ite_eq_right (by simp), hin, List.getElem?_map] at h
  cases hL : (z.freshSides (e.after.disk.boundary ++ e.child.boundary))[y]? with
  | none => rw [hL] at h; simp at h
  | some L =>
    rw [hL, Option.map_some, Option.getD_some] at h
    obtain ⟨⟨v', d⟩, h2, h3⟩ := List.mem_map.1 h
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h3
    obtain ⟨c1, c2, c3, -⟩ := fresh_active hv (y := y) (v := v') (d := d) (by rw [hL]; exact h2)
    exact ⟨rfl, (p1 _ c1 c2 c3).imp (fun h => h.trans act.symm) fun h => h.trans hp.symm⟩
end CriticalFK.P2247
