import CriticalFK.P2121Count
import CriticalFK.P1192Chain
import CriticalFK.P1649Loc
import CriticalFK.P1336Stage

/-! P2121: the states before and after the pieces and at the births, in one realized chart. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2121
open I01 P1192
open P873 (child birth)

variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks}

theorem caller_ok {a : S12.Address} {d} (hd : mosaicCaller x a = some d) : P656.CallerValid d :=
  P1649.caller_valid d hd

/-- The active slot of the first state is the source. -/
theorem pointed_birth {a : S12.Address} {d} (hd : mosaicCaller x a = some d) :
    pointed (birth x d) = d.disk.boundary.rotate d.sourceIndex := by
  have hv := caller_ok hd
  change d.disk.boundary.rotate (d.disk.boundary.idxOf (birth x d).frame.active) = _
  rcases hv.2.2 with hs | h0
  · rw [← P656.boundary_length] at hs
    have : (birth x d).frame.active = d.disk.boundary[d.sourceIndex] := by
      change (frameAt _ _ _).active = _
      rw [P656.frameAt_active _ hs, List.getElem?_eq_getElem hs]; rfl
    rw [this, List.Nodup.idxOf_getElem (P656.boundary_nodup d.disk hv.1)]
  · have : d.disk.boundary = [] := List.length_eq_zero_iff.1 ((P656.boundary_length _).trans h0)
    rw [this]; simp

theorem piece_get {t : ℕ} {r : MosaicRequest} (ht : (P1752.reqs c)[t]? = some r) :
    (finiteMosaicPieces x P c.key.requests m)[t]? = some (P1752.pieceOf c x P m t r) := P1302.piece_at ht

/-- What a piece of the chain shows before it. -/
theorem before_eq (hx : c.Realized x P m) {t : ℕ} {r : MosaicRequest} (ht : (P1752.reqs c)[t]? = some r) (hr : InU r) :
    (P1752.pieceOf c x P m t r).before = mosaicState x r.address (P1752.pieceOf c x P m t r).first := by
  rcases hr with hr | hr | ⟨a, u, rfl⟩
  · cases r <;> first | rfl | cases hr
  · obtain ⟨z, e, -, k2, -, k4, -⟩ := P1647.jump_read ht hr ((P865.adm_of hx.1).valid t r ht)
    exact k4.trans k2.symm
  · rfl

theorem after_eq (hx : c.Realized x P m) {t : ℕ} {r : MosaicRequest} (ht : (P1752.reqs c)[t]? = some r)
    (hr : r.isSweep = true ∨ r.isJump = true) :
    (P1752.pieceOf c x P m t r).after = mosaicState x r.address (P1752.pieceOf c x P m t r).last := by
  rcases hr with hr | hr
  · cases r <;> first | rfl | cases hr
  · obtain ⟨z, e, -, k2, k3, k4, k5⟩ := P1647.jump_read ht hr ((P865.adm_of hx.1).valid t r ht)
    obtain ⟨e', h1, h2, h3, -⟩ := P1960.jump_get hx ht hr
    obtain rfl : e = e' := Option.some.inj (k3.symm.trans h3)
    obtain ⟨d, hd⟩ := P1118.caller_of_state k2
    have h4 : (P1752.pieceOf c x P m t r).after = some e.after := P1336.jump_after hr k4 k5
    rw [h4, h2, mosaicState, hd]
    have h5 : (callerTrace x.2.1 d)[(P1752.pieceOf c x P m t r).first]? = some e := by
      rw [← h3, mosaicTrace, hd]; rfl
    simp [h5]

/-- A piece which begins at the birth of its caller. -/
theorem before_birth (hx : c.Realized x P m) {t : ℕ} {r : MosaicRequest} (ht : (P1752.reqs c)[t]? = some r) (hr : InU r)
    (h0 : (P1752.pieceOf c x P m t r).first = 0) : beforePoint c t x P m = birthPoint r.address x P m := by
  have h1 := before_eq hx ht hr
  rw [h0] at h1
  unfold beforePoint birthPoint
  rw [piece_get ht]
  simp only [Option.bind_eq_bind, Option.bind_some, P562.readMosaicPiece_request]
  rcases hd : mosaicCaller x r.address with _ | d
  · rfl
  · simp only [Option.bind_some]
    rw [h1, P873.state_zero hd]
    simp only [Option.bind_some, pointed_birth hd]

/-- A piece which begins where another one ends. -/
theorem before_after (hx : c.Realized x P m) {t j : ℕ} {r s : MosaicRequest} (ht : (P1752.reqs c)[t]? = some r) (hr : InU r)
    (hj : (P1752.reqs c)[j]? = some s) (hs : s.isSweep = true ∨ s.isJump = true) (ha : s.address = r.address)
    (h : (P1752.pieceOf c x P m j s).last = (P1752.pieceOf c x P m t r).first) : beforePoint c t x P m = afterPoint c j x P m := by
  unfold beforePoint afterPoint
  rw [piece_get ht, piece_get hj]
  simp only [Option.bind_eq_bind, Option.bind_some, P562.readMosaicPiece_request]
  rw [before_eq hx ht hr, after_eq hx hj hs, ha, h]

/-- The child which leaves at a designated jump. -/
theorem child_born (hx : c.Realized x P m) {j : ℕ} {r : MosaicRequest} (hj : (P1752.reqs c)[j]? = some r) (hr : r.isJump = true)
    {n : S12.Address} {s : ℕ} (ha : r.address = n) {d} (hd : mosaicCaller x (child n s) = some d)
    (h : P1302.childStep x (child n s) = some (P1752.pieceOf c x P m j r).first) :
    childCaller c j x P m = some d := by
  subst ha
  obtain ⟨d', l, e, h1, h2, h3, h4⟩ := P1596.child_exists hd
  obtain rfl : l = (P1752.pieceOf c x P m j r).first := Option.some.inj (h2.symm.trans h)
  obtain ⟨e', h5, -, h6, -⟩ := P1960.jump_get hx hj hr
  obtain rfl : e = e' := Option.some.inj (h3.symm.trans h6)
  unfold childCaller
  rw [piece_get hj]
  simp only [Option.bind_eq_bind, Option.bind_some, P562.readMosaicPiece_request, h1, h5, List.head?_cons]
  rw [h4]

end CriticalFK.P2121
