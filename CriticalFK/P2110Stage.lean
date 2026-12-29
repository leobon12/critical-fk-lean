import CriticalFK.P2110Names

/-! P2110, part 5: what the pieces of one stage read: first and last step of moving requests, ends of slices and lengths of rings. -/
noncomputable section
open Set
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2110
open I01 P2069
open P1995 (jumpOf)

variable {S : Stage} {i : ℕ}

/-- The step of a cut of a clock at this stage. -/
def stepAt (S : Stage) (A : S12.Address) (t : MosaicTime) : ℕ := requestStep S.x S.P (mosaicRequests S.h) S.m A t

theorem piece_eq {r : MosaicRequest} (h : S.req i = some r) : S.piece i = some (readMosaicPiece S.x S.P (mosaicRequests S.h) S.m i r) := P1159.piece_at h

theorem sweep_steps {A t t'} (h : S.req i = some (.sweep A t t')) : S.first i = stepAt S A t ∧ S.last i = stepAt S A t' := by
  unfold Stage.first Stage.last; rw [piece_eq h]; exact ⟨rfl,rfl⟩

theorem terminal_steps {A t} (h : S.req i = some (.terminal A t)) : S.first i = stepAt S A t ∧ S.last i = stepAt S A t := by
  unfold Stage.first Stage.last; rw [piece_eq h]; exact ⟨rfl,rfl⟩

theorem central_ends {t t'} (h : S.req i = some (.central t t')) : S.first i = 0 ∧ S.ring i = palmBlue S.x ∧
    ∀ b, S.slice i b = ⌊(palmBlue S.x : ℝ) * mosaicTime S.m (if b then t' else t)⌋₊ := by
  unfold Stage.first Stage.ring Stage.slice; rw [piece_eq h]
  exact ⟨rfl,rfl,fun b => by cases b <;> rfl⟩

/-- Runs of a step. -/
def runsOf : F14.Step → List ℕ
  | .face _ v => v
  | _ => []

/-- **The piece of a jump request.** -/
theorem jump_steps {r : MosaicRequest} (h : S.req i = some r) {f ε} (hj : jumpOf r = some (f,ε)) {k e} (he : mosaicJump S.x r.address S.P ε f (S.m.2[i]?.getD 0) = some (k,e)) :
    S.first i = k ∧ S.last i = k + 1 ∧ (S.piece i).bind (·.events.head?) = some e := by
  unfold Stage.first Stage.last; rw [piece_eq h]
  cases r <;> simp only [jumpOf, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hj <;> obtain ⟨rfl, rfl⟩ := hj <;>
    simp only [MosaicRequest.address] at he <;> simp [readMosaicPiece, MosaicRequest.address, he]

theorem jump_none {r : MosaicRequest} (h : S.req i = some r) {f ε} (hj : jumpOf r = some (f,ε)) (he : mosaicJump S.x r.address S.P ε f (S.m.2[i]?.getD 0) = none) :
    (S.piece i).bind (·.events.head?) = none := by
  rw [piece_eq h]
  cases r <;> simp only [jumpOf, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hj <;> obtain ⟨rfl, rfl⟩ := hj <;>
    simp only [MosaicRequest.address] at he <;> simp [readMosaicPiece, MosaicRequest.address, he]

theorem chunk_ends {A ε t t'} (h : S.req i = some (.chunk A ε t t')) {k e} (he : mosaicJump S.x A S.P ε true (S.m.2[i]?.getD 0) = some (k,e)) :
    S.ring i = (runsOf e.step).length ∧ ∀ b, S.slice i b = ⌊((runsOf e.step).length : ℝ) * mosaicTime S.m (if b then t' else t)⌋₊ := by
  unfold Stage.ring Stage.slice; rw [piece_eq h]
  constructor
  · simp only [Option.map_some, Option.getD_some, readMosaicPiece, MosaicRequest.address, he, P1302.place]
    cases hs : e.step <;> simp [runsOf, hs]
  · intro b
    simp only [Option.map_some, Option.getD_some, readMosaicPiece, MosaicRequest.address, he]
    cases b <;> cases hs : e.step <;> simp [runsOf]

/-- The designated step. -/
theorem designated_eq {r : MosaicRequest} (h : S.req i = some r) {f ε} (hj : jumpOf r = some (f,ε)) {k e} (he : mosaicJump S.x r.address S.P ε f (S.m.2[i]?.getD 0) = some (k,e)) :
    stepAt S r.address (.beforeJump i) = k ∧ stepAt S r.address (.afterJump i) = k + 1 := by
  have hk : (mosaicJumpIndices S.x r.address S.P ε f)[S.m.2[i]?.getD 0]? = some k := by
    unfold mosaicJump at he
    obtain ⟨k',h1,h2⟩ := Option.bind_eq_some_iff.1 he
    obtain ⟨e',-,h3⟩ := Option.bind_eq_some_iff.1 h2
    cases h3; exact h1
  have h' : (mosaicRequests S.h)[i]? = some r := h
  unfold stepAt requestStep designatedStep
  dsimp only
  rw [h']
  cases r <;> simp only [jumpOf, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hj <;> obtain ⟨rfl, rfl⟩ := hj <;>
    simp only [MosaicRequest.address] at hk ⊢ <;> simp [hk]

end CriticalFK.P2110
