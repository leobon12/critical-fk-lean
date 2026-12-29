import CriticalFK.P2113Rings
import CriticalFK.P2111

/-! P2113: one admissible stage: the numbers of `P2069.Stage` as the readings of `P2113Pair`. -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P2113
open I01 P965 P1995 P2069

def Run.stage (A : Run) (j : ℕ) : Stage := ⟨A.X j, A.P j, A.h, A.m⟩
/-- Step number of a time at the caller n. -/
def Stp (S : Stage) (n : S12.Address) (t : MosaicTime) : ℕ := requestStep S.x S.P (mosaicRequests S.h) S.m n t
def Adms (S : Stage) : Prop := finiteMosaicAdmissible S.x S.P S.h S.m
/-- The step of the jump number i. -/
def evt (S : Stage) (i : ℕ) : Option (PeelEvent (ST1.representative S.x.2.1.1.1)) := P866.jumpEvent S.code S.x S.P S.m i

variable {S : Stage} {i : ℕ} {r : MosaicRequest}

theorem piece_eq (hi : S.req i = some r) : S.piece i = some (readMosaicPiece S.x S.P (mosaicRequests S.h) S.m i r) := P1159.piece_at hi

theorem des (hA : Adms S) (hi : S.req i = some r) (hj : r.isJump = true) : (designatedStep S.x S.P (mosaicRequests S.h) S.m r.address i).isSome := by
  obtain ⟨k, h1, -⟩ := P1644.jump_ok (n := r.address) hi rfl hj (hA.2.1 _ (P1311.piece_mem hi))
  rw [h1]; rfl

theorem first_eq (hA : Adms S) (hi : S.req i = some r) : S.first i = Stp S r.address (P1983.beg i r) ∧ S.last i = Stp S r.address (P1983.en i r) := by
  have := P1983.ends (w := S.x) (P := S.P) (m := S.m) (q := mosaicRequests S.h) hi fun h => des hA hi h
  unfold Stage.first Stage.last
  rw [piece_eq hi]
  exact this

/-- The step of a jump request. -/
theorem jump_data (hA : Adms S) (hi : S.req i = some r) (hj : r.isJump = true) : ∃ z e, P965.jumpAt S.x S.P S.h S.m r.address i z e ∧ evt S i = some e ∧ S.first i = Stp S r.address (.beforeJump i) ∧ S.last i = S.first i + 1 ∧
    ((∃ s k, e.step = .bridge s k) ∧ P865.isRing r = false ∨ ∃ s runs, e.step = .face s runs ∧ P865.isRing r = true) := by
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 (des hA hi hj)
  obtain ⟨e, h1, h2, h3, h5, -, -, h6⟩ := P1983.jump_of (w := S.x) (P := S.P) (m := S.m) (q := mosaicRequests S.h) hi hj hl
  have e0 : requestStep S.x S.P (mosaicRequests S.h) S.m r.address (.beforeJump i) = l := by simp [requestStep, hl]
  obtain ⟨c, hc⟩ : ∃ c, mosaicCaller S.x r.address = some c := by
    by_contra h
    have : mosaicTrace S.x r.address = [] := by
      cases h4 : mosaicCaller S.x r.address with
      | none => simp [mosaicTrace, h4]
      | some c => exact absurd ⟨c, h4⟩ h
    rw [this] at h1; cases h1
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (P1513.state_isSome hc (List.getElem?_eq_some_iff.1 h1).1.le)
  refine ⟨z, e, ⟨by rw [e0]; exact hz, by rw [e0]; exact h1⟩, ?_, ?_, ?_, ?_⟩
  · have : evt S i = (S.piece i).bind (·.events.head?) := rfl
    rw [this, piece_eq hi, Option.bind_some, h5]; rfl
  · unfold Stage.first Stp; rw [piece_eq hi, e0]; exact h2
  · unfold Stage.first Stage.last; rw [piece_eq hi]
    change (readMosaicPiece S.x S.P (mosaicRequests S.h) S.m i r).last = (readMosaicPiece S.x S.P (mosaicRequests S.h) S.m i r).first + 1
    rw [h2, h3]
  · rcases h6 with h | ⟨s, runs, a, b, -⟩
    · exact .inl h
    · exact .inr ⟨s, runs, a, b⟩

/-- Ends of a slice are ring numbers. -/
theorem slice_eq (hA : Adms S) (hi : S.req i = some r) (hc : r.isChunk = true) (hf : ∀ n ε, r ≠ .face n ε) (e : Bool) :
    (S.slice i e : ℤ) = P1681.ringNum S.x S.P S.h S.m false i (match r with | .central a b | .chunk _ _ a b => if e then b else a | _ => .start) := by
  unfold Stage.slice
  rw [piece_eq hi]
  cases r with
  | central a b =>
    simp only [Option.map_some, Option.getD_some, P1681.ringNum, P1681.ringLen_central hi, Bool.false_eq_true, ite_false, Nat.cast_inj]
    cases e <;> rfl
  | chunk n ε a b =>
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 (des hA hi rfl)
    obtain ⟨e₁, h1, -, -, -, -, -, h6⟩ := P1983.jump_of (w := S.x) (P := S.P) (m := S.m) (q := mosaicRequests S.h) hi rfl hl
    rcases h6 with ⟨-, h⟩ | ⟨s, runs, h7, -, -, h8⟩
    · cases h
    obtain ⟨h9, h10, -⟩ := h8 _ _ _ _ rfl
    obtain ⟨z, e₂, h11, h12, -⟩ := jump_data hA hi rfl
    have : e₂ = e₁ := by
      have e0 : requestStep S.x S.P (mosaicRequests S.h) S.m n (.beforeJump i) = l := by simp only [requestStep]; rw [show designatedStep S.x S.P (mosaicRequests S.h) S.m n i = some l from hl]; rfl
      have := h11.2
      rw [show MosaicRequest.address (.chunk n ε a b) = n from rfl, e0] at this
      exact Option.some.inj (this.symm.trans h1)
    subst this
    simp only [Option.map_some, Option.getD_some, P1681.ringNum, P1681.ringLen_chunk hi h11 h7, Bool.false_eq_true, ite_false, Nat.cast_inj]
    cases e
    · exact h9
    · exact h10
  | face n ε => exact absurd rfl (hf n ε)
  | _ => cases hc

/-- A whole ring. -/
theorem face_slice (hA : Adms S) {n ε} (hi : S.req i = some (.face n ε)) {z e s runs} (hj : P965.jumpAt S.x S.P S.h S.m n i z e) (hs : e.step = .face s runs) (b : Bool) : S.slice i b = if b then runs.length else 0 := by
  unfold Stage.slice
  rw [piece_eq hi]
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 (des hA hi rfl)
  obtain ⟨e₁, h1, -, -, -, -, -, h6⟩ := P1983.jump_of (w := S.x) (P := S.P) (m := S.m) (q := mosaicRequests S.h) hi rfl hl
  rcases h6 with ⟨-, h⟩ | ⟨s, runs, h7, -, h8, -⟩
  · cases h
  obtain ⟨h9, h10⟩ := h8 _ _ rfl
  have : e = e₁ := by
    have e0 : requestStep S.x S.P (mosaicRequests S.h) S.m n (.beforeJump i) = l := by simp only [requestStep]; rw [show designatedStep S.x S.P (mosaicRequests S.h) S.m n i = some l from hl]; rfl
    have := hj.2
    rw [e0] at this
    exact Option.some.inj (this.symm.trans h1)
  subst this
  cases h7.symm.trans hs
  simp only [Option.map_some, Option.getD_some]
  cases b
  · exact h9
  · exact h10

end CriticalFK.P2113
