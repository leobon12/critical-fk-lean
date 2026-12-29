import CriticalFK.P2122Steps
import CriticalFK.P1192Side
import CriticalFK.P1649Loc
import CriticalFK.P1192Chain

/-! P2122: the window of one moving piece of a chart, as numbers read from the sample, and the positions of the
labels of the pool on the boundary in front of the piece. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2122
open I01 S08 P965 P656 P1192 F14

/-- Slots which piece t swallows on one side. -/
def lossAt (c : FiniteChartCode) (t : ℕ) (σ : Side) (x : PalmSample) (P : ℝ) (m : MosaicMarks) : ℕ :=
  (((finiteMosaicPieces x P c.key.requests m)[t]?).map fun q => loss x q.request.address q.first q.last σ).getD 0

/-- New slots of piece t on one side. -/
def gainAt (c : FiniteChartCode) (t : ℕ) (σ : Side) (x : PalmSample) (P : ℝ) (m : MosaicMarks) : ℕ :=
  (((finiteMosaicPieces x P c.key.requests m)[t]?).map fun q => gain x q.request.address q.first q.last σ).getD 0

/-- Length of the boundary in front of piece t. -/
def lengthAt (c : FiniteChartCode) (t : ℕ) (x : PalmSample) (P : ℝ) (m : MosaicMarks) : ℕ :=
  ((beforePoint c t x P m).map fun v => v.2.length).getD 0

/-- Position of label number k of the pool in front of piece t, if its slot is there and eligible. -/
def spotAt (c : FiniteChartCode) (t k : ℕ) (x : PalmSample) (P : ℝ) (m : MosaicMarks) : Option ℕ :=
  (beforePoint c t x P m).bind fun v => (v.1.targetAt x.2.1 k).bind fun s =>
    if s ∈ v.1.eligible ∧ s ∈ v.2 then some (v.2.idxOf s) else none

/-- The place where the survivors of piece t begin or end. -/
def edgeAt (c : FiniteChartCode) (t : ℕ) (σ : Side) (x : PalmSample) (P : ℝ) (m : MosaicMarks) : ℝ :=
  match σ with
  | .left => lossAt c t .left x P m
  | .right => (lengthAt c t x P m : ℝ) - lossAt c t .right x P m

/-- Scaled distance of label number k from the end of the survivors; 1 for a label which is not there. -/
def gapAt (c : FiniteChartCode) (t k : ℕ) (σ : Side) (x : PalmSample) (P : ℝ) (m : MosaicMarks) : ℝ :=
  ((spotAt c t k x P m).map fun i => |(i:ℝ) - edgeAt c t σ x P m| / P).getD 1

variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks}

theorem marks_eq (h : c.Realized x P m) : c.key.marks = chartMarkKeys x c.key.requests :=
  (congrArg (fun e : FiniteChartCode => e.key.marks) h.2).symm

/-- All facts about one moving piece. -/
structure PieceWindow (c : FiniteChartCode) (t : ℕ) (x : PalmSample) (P : ℝ) (m : MosaicMarks)
    (d : FanCaller (ST1.representative x.2.1.1.1)) (B B' : List ℕ) (T : ℕ) : Prop where
  before : beforePoint c t x P m = some (d,B)
  after : afterPoint c t x P m = some (d,B')
  valid : P656.CallerValid d
  nodup : B.Nodup
  window : Window x d B B' (lossAt c t .left x P m) (lossAt c t .right x P m) (gainAt c t .left x P m) (gainAt c t .right x P m) T
  target : ∃ k s b, (b,k+1) ∈ c.key.marks ∧ d.targetAt x.2.1 k = some s ∧ B[T]? = some s ∧ s ∈ d.eligible

theorem PieceWindow.spot {t : ℕ} {d B B' T} (h : PieceWindow c t x P m d B B' T) {k s i : ℕ} (h1 : d.targetAt x.2.1 k = some s)
    (h2 : s ∈ d.eligible) (h3 : B[i]? = some s) : spotAt c t k x P m = some i := by
  obtain ⟨q1,q2⟩ := List.getElem?_eq_some_iff.1 h3
  have h4 : s ∈ B := q2 ▸ List.getElem_mem _
  simp only [spotAt, h.before, Option.bind_some, h1]
  rw [ite_eq_left_of_eq_true _ _ (by simp [h2, h4]), ← q2, h.nodup.idxOf_getElem]

/-- **The steps of a moving piece.** -/
theorem piece_steps (h : c.Realized x P m) {t : ℕ} {r} {p : MosaicPiece x} (hr : requestAt c t = some r) (hm : r.isSweep = true ∨ r.isJump = true)
    (hp : (finiteMosaicPieces x P c.key.requests m)[t]? = some p) (hq : p.request = r) :
    ∃ d z z', p.before = some z ∧ p.after = some z' ∧ mosaicCaller x r.address = some d ∧ p.first < p.last ∧
      p.last ≤ (mosaicTrace x r.address).length ∧
      mosaicState x r.address p.first = some z ∧ mosaicState x r.address p.last = some z' := by
  have hv := h.1.2.1 p (List.mem_of_getElem? hp)
  have hread := P1118.piece_get hp
  rw [hq] at hread
  obtain ⟨z,hz⟩ := Option.isSome_iff_exists.1 hv.2.1
  obtain ⟨z',hz'⟩ := Option.isSome_iff_exists.1 hv.2.2.1
  -- steps of the piece
  have key : ∃ d, mosaicCaller x r.address = some d ∧ p.first < p.last ∧ p.last ≤ (mosaicTrace x r.address).length ∧
      mosaicState x r.address p.first = some z ∧ mosaicState x r.address p.last = some z' := by
    rcases hm with hm | hm
    · cases r <;> simp only [MosaicRequest.isSweep, Bool.false_eq_true] at hm
      rename_i a u v
      have e1 : mosaicState x a p.first = some z := by rw [hread] at hz ⊢; exact hz
      have e2 : mosaicState x a p.last = some z' := by rw [hread] at hz' ⊢; exact hz'
      have h5 := hv.2.2.2
      rw [hq] at h5
      have hd : ∃ d, mosaicCaller x a = some d := by
        cases hc : mosaicCaller x a with
        | none => simp [mosaicState, hc] at e1
        | some d => exact ⟨d,rfl⟩
      obtain ⟨d,hd⟩ := hd
      exact ⟨d,hd,h5.2.2.1,P1374.state_length (Option.isSome_iff_exists.2 ⟨z',e2⟩),e1,e2⟩
    · have hd : ∃ d, mosaicCaller x r.address = some d := by
        cases hc : mosaicCaller x r.address with
        | some d => exact ⟨d,rfl⟩
        | none =>
          exfalso
          rw [hread] at hz
          cases r <;> simp only [MosaicRequest.isJump, Bool.false_eq_true] at hm <;>
            simp only [readMosaicPiece, mosaicJump, mosaicJumpIndices, mosaicTrace, MosaicRequest.address, mosaicState] at hz hc <;>
            simp [hc] at hz
      obtain ⟨d,hd⟩ := hd
      have hv' := hv
      rw [hread] at hv'
      obtain ⟨e,y,h1,h2,h3,-⟩ := P872.jump_read hd hm rfl hv'
      rw [← hread] at h1 h2 h3
      obtain ⟨y',-,-,-,-,h4⟩ := P872.step_data hd h1
      have hl := (List.getElem?_eq_some_iff.1 h1).1
      have hb : p.before = mosaicState x r.address p.first ∧ p.after = mosaicState x r.address p.last := by
        rw [h3, h4]
        have hpe : p.events.head? = some e ∧ p.after = p.events.head?.map (·.after) ∧ p.before = mosaicState x r.address p.first := by
          cases r <;> simp only [MosaicRequest.isJump, Bool.false_eq_true] at hm
          all_goals
            rw [hread] at h1 hz ⊢
            simp only [readMosaicPiece, MosaicRequest.address] at h1 hz ⊢
            split at hz
            · simp at hz
            · rename_i j e' hj
              obtain ⟨j',h4,h5⟩ := Option.bind_eq_some_iff.1 hj
              obtain ⟨e'',h6,h7⟩ := Option.bind_eq_some_iff.1 h5
              cases Option.some.inj h7
              simp only [hj] at h1 ⊢
              cases h6.symm.trans h1
              exact ⟨by simp,by simp,by simp⟩
        exact ⟨hpe.2.2,by rw [hpe.2.1, hpe.1]; rfl⟩
      exact ⟨d,hd,by omega,by omega,hb.1 ▸ hz,hb.2 ▸ hz'⟩
  obtain ⟨d,k⟩ := key
  exact ⟨d,z,z',hz,hz',k⟩

/-- **The window of a moving piece.** -/
theorem piece_window (h : c.Realized x P m) {t : ℕ} (ht : Moves c t) : ∃ d B B' T, PieceWindow c t x P m d B B' T := by
  obtain ⟨r,hr,hm⟩ := ht
  have hg := P1192.pieces_get c x P m t
  rw [hr] at hg
  obtain ⟨p,hp,hq⟩ := Option.map_eq_some_iff.1 hg
  obtain ⟨d,z,z',hz,hz',hd,h1,h2,h3,h4⟩ := piece_steps h hr hm hp hq
  have hw := window hd h1 h2 h3 h4
  have el : ∀ σ, lossAt c t σ x P m = loss x r.address p.first p.last σ := fun σ => by simp [lossAt, hp, hq]
  have eg : ∀ σ, gainAt c t σ x P m = gain x r.address p.first p.last σ := fun σ => by simp [gainAt, hp, hq]
  have hval := P1649.caller_valid d hd
  have h0 : 0 < (mosaicTrace x r.address).length := by omega
  refine ⟨d,pointed z,pointed z',_,?_,?_,hval,?_,by simpa only [el, eg] using hw,?_⟩
  · simp only [beforePoint, hp, Option.bind_eq_bind, Option.bind_some, hz]
    rw [hq, hd]; rfl
  · simp only [afterPoint, hp, Option.bind_eq_bind, Option.bind_some, hz']
    rw [hq, hd]; rfl
  · exact List.nodup_rotate.2 (P656.boundary_nodup z.disk (P1649.valid_state hd h0 h3).1)
  · have hT : (d.target x.2.1).isSome := by
      by_contra hn
      have : mosaicTrace x r.address = [] := by simp [mosaicTrace, hd, callerTrace, Option.not_isSome_iff_eq_none.1 hn]
      rw [this] at h0; simp at h0
    obtain ⟨s,hs⟩ := Option.isSome_iff_exists.1 hT
    have hs' := hs
    unfold FanCaller.target at hs'
    split_ifs at hs' with he
    refine ⟨Nat.find he,s,poolBirth x r.address,?_,hs',by rw [hw.target, hs],(P656.target_spec hs).1⟩
    rw [marks_eq h]
    refine List.mem_dedup.2 (List.mem_flatMap.2 ⟨r,List.mem_of_getElem? hr,?_⟩)
    have hk : (poolBirth x r.address,Nat.find he+1) ∈ callerMarkKeys x r.address := by
      have : targetPoolIndex x r.address = some (Nat.find he) := by simp only [targetPoolIndex, hd, dite_eq_left_of_eq_true (eq_true he)]
      simp [callerMarkKeys, this]
    cases r <;> simp only [MosaicRequest.isJump, MosaicRequest.isSweep, Bool.false_eq_true, or_self] at hm <;> exact hk

end CriticalFK.P2122
