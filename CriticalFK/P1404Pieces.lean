import CriticalFK.P1404States

/-! P1404: each piece of the chart is the same piece, up to the frames which nobody reads. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1404
open I01 S03 P873 P872 P865 P564
open P874 (IsFresh)

variable {k : ℕ} {M : ST1.F (ST4.size k)} {t : ST1.Flag (ST4.size k)} {w v : Tape M}
  {P : ℝ} {q : MosaicRequests} {m : MosaicMarks}

theorem state_zero {x : PalmSample} {a : S12.Address} : diskOf (mosaicState x a 0) = (mosaicCaller x a).map (·.disk) := by
  unfold mosaicState
  cases mosaicCaller x a <;> rfl

/-- A fresh birth of the chart is needed by another request. -/
theorem fresh_needs {x : PalmSample} (A : Alive x P q m) {i : ℕ} {a : S12.Address} (hi : q[i]? = some (MosaicRequest.fresh a)) : ∃ l j r, Needs x P q m a l j r := by
  obtain ⟨-, -, -, c, hc, -, -, -, r, hr, ha, h1, h2, h3⟩ := A.valid i _ hi
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hr
  have hp : Plain r := ⟨by rintro ⟨s, u, h⟩; exact h3 s u h, fun b h => h1 (by rw [h] at ha ⊢; rw [← ha]; rfl)⟩
  have hv := A.valid j r hj
  have hl : 0 < (readMosaicPiece x P q m j r).last := by
    cases r with
    | fresh b => exact absurd rfl (hp.2 b)
    | central s u => exact absurd rfl (h3 s u)
    | sweep b s u => exact (Nat.zero_le _).trans_lt hv.2.2.2.2.2.1
    | terminal b s =>
      obtain rfl : b = a := ha
      exact hv.2.2.2.2 fun h => h2 (by rw [h])
    | bridge b ε | face b ε | chunk b ε s u =>
      obtain ⟨e, z, -, -, hl, -⟩ := jump_read (hc) rfl ha hv
      rw [hl]; omega
  exact ⟨0, j, r, hj, hp, .inl ⟨ha, hl⟩⟩

theorem fresh_congr {x y : PalmSample} {a b : S12.Address} (h : (mosaicCaller x a).map (·.fresh) = (mosaicCaller y b).map (·.fresh)) :
    isFresh x a = isFresh y b := congrArg (·.getD false) h

variable (A : Alive (tapeAt M t w) P q m) (H : Hidden (tapeAt M t w) P q m v.2)
include A H

theorem twin_get {i : ℕ} {r : MosaicRequest} (hi : q[i]? = some r) (hr : ¬ IsCentral r) (hf : ¬ IsFresh r) :
    ∃ c c', mosaicCaller (tapeAt M t w) r.address = some c ∧ mosaicCaller (tapeAt M t (w.1, v.2)) r.address = some c' ∧
      Twin (tapeAt M t w) v.2 c c' := by
  obtain ⟨c, hc⟩ := caller_of (A.valid i r hi) hr
  obtain ⟨c', hc', h⟩ := twin_of A H hi ⟨hr, fun a h => hf ⟨a, h⟩⟩ .refl hc
  exact ⟨c, c', hc, hc', h⟩

theorem soft_piece {i : ℕ} {r : MosaicRequest} (hi : q[i]? = some r) :
    Soft (u := w) (v := (w.1, v.2)) (readMosaicPiece (tapeAt M t w) P q m i r) (readMosaicPiece (tapeAt M t (w.1, v.2)) P q m i r) := by
  have hv := A.valid i r hi
  have hsame : ∀ {p : MosaicPiece (tapeAt M t w)} {p' : MosaicPiece (tapeAt M t (w.1, v.2))}, p' = conv w (w.1, v.2) p →
      isFresh (tapeAt M t (w.1, v.2)) p.request.address = isFresh (tapeAt M t w) p.request.address → Soft p p' := by
    rintro p p' rfl h; exact .hard p h
  have hfr : ¬ IsCentral r → ¬ IsFresh r → isFresh (tapeAt M t (w.1, v.2)) r.address = isFresh (tapeAt M t w) r.address := by
    intro h1 h2
    obtain ⟨c, c', hc, hc', T⟩ := twin_get A H hi h1 h2
    exact fresh_congr (by rw [hc, hc']; exact congrArg some T.fresh)
  cases r with
  | fresh a =>
    obtain ⟨l, j, r, hN⟩ := fresh_needs A hi
    refine hsame ?_ (fresh_congr (congrArg _ (caller_agree A H a hN)))
    have hs := state_need A H hN (Nat.zero_le _)
    exact congrArg (fun z => (⟨.fresh a, 0, 0, z, z, [], 0, 0⟩ : MosaicPiece (tapeAt M t (w.1, v.2)))) hs
  | central s u =>
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 hv.2.1
    have hz : mosaicState (tapeAt M t w) [] 0 = some z := hz
    obtain ⟨c, hc⟩ := P1118.caller_of_state hz
    obtain ⟨pair, hp, h⟩ := Option.bind_eq_some_iff.mp hc
    have hc' : mosaicCaller (tapeAt M t (w.1, v.2)) [] = some (freshCaller (tapeAt M t (w.1, v.2)).2.1 pair.1 true) :=
      Option.bind_eq_some_iff.2 ⟨pair, hp, rfl⟩
    cases Option.some.inj h
    have hd : diskOf (mosaicState (tapeAt M t (w.1, v.2)) [] 0) = diskOf (mosaicState (tapeAt M t w) [] 0) := by
      rw [state_zero, state_zero, hc, hc']; rfl
    exact .central s u 0 _ _ _ _ _ _ _ hd hd (by unfold isFresh; rw [hc]; rfl) (by unfold isFresh; rw [hc']; rfl)
  | sweep a s u =>
    obtain ⟨-, -, -, h1, h2, h3, -⟩ := hv
    have hf := hfr (by rintro ⟨_, _, h⟩; cases h) (by rintro ⟨_, h⟩; cases h)
    have hN : Needs (tapeAt M t w) P q m a (requestStep (tapeAt M t w) P q m a u - 1) i (.sweep a s u) :=
      ⟨hi, ⟨by rintro ⟨_, _, h⟩; (cases h), fun a h => by cases h⟩, .inl ⟨rfl, Nat.sub_lt ((Nat.zero_le _).trans_lt h3) one_pos⟩⟩
    have h3' : requestStep (tapeAt M t w) P q m a s < requestStep (tapeAt M t w) P q m a u := h3
    have t1 : requestStep (tapeAt M t (w.1, v.2)) P q m a s = _ := (time_need A H h1).2
    have t2 : requestStep (tapeAt M t (w.1, v.2)) P q m a u = _ := (time_need A H h2).2
    have s1 : mosaicState (tapeAt M t (w.1, v.2)) a _ = _ := state_need A H hN (j := requestStep (tapeAt M t w) P q m a s) (by omega)
    have s2 : mosaicState (tapeAt M t (w.1, v.2)) a _ = _ := state_need A H hN (j := requestStep (tapeAt M t w) P q m a u) (by omega)
    have s3 := trace_need A H hN
    rw [Nat.sub_add_cancel (by omega)] at s3
    refine hsame ?_ hf
    simp only [readMosaicPiece, MosaicRequest.address, conv, t1, t2, s1, s2]
    refine congrArg (fun e => (⟨.sweep a s u, _, _, _, _, e, 0, 0⟩ : MosaicPiece (tapeAt M t (w.1, v.2)))) ?_
    have hdt : ∀ N : List (PeelEvent (ST1.representative M)), ∀ l r, (N.drop l).take (r - l) = (N.take r).drop l := fun N l r => by
      rw [List.drop_take]
    exact (hdt _ _ _).trans ((congrArg (List.drop _) s3).trans (hdt _ _ _).symm)
  | terminal a s =>
    obtain ⟨c, c', hc, hc', T⟩ := twin_get A H hi (by rintro ⟨_, _, h⟩; cases h) (by rintro ⟨_, h⟩; cases h)
    have hf := hfr (by rintro ⟨_, _, h⟩; cases h) (by rintro ⟨_, h⟩; cases h)
    have hc : mosaicCaller (tapeAt M t w) a = some c := hc
    have hc' : mosaicCaller (tapeAt M t (w.1, v.2)) a = some c' := hc'
    obtain ⟨-, -, -, h1, h2⟩ := hv
    have t1 : requestStep (tapeAt M t (w.1, v.2)) P q m a s = _ := (time_need A H h1).2
    by_cases h0 : requestStep (tapeAt M t w) P q m a s = 0
    · have hd : diskOf (mosaicState (tapeAt M t (w.1, v.2)) a 0) = diskOf (mosaicState (tapeAt M t w) a 0) := by
        rw [state_zero, state_zero, hc, hc']; exact congrArg some T.disk
      by_cases hb : c.fresh = true
      · have := Soft.start (t := t) (u := w) (v := (w.1, v.2)) a s 0 (mosaicState (tapeAt M t w) a 0) (mosaicState (tapeAt M t w) a 0) []
          0 0 _ _ hd hd (by unfold isFresh; rw [hc]; exact hb) (by unfold isFresh; rw [hc']; exact T.fresh.trans hb)
        simp only [readMosaicPiece, MosaicRequest.address, t1, h0]
        exact this
      · obtain ⟨h3, h4⟩ := T.same (by simpa using hb)
        have hs : mosaicState (tapeAt M t (w.1, v.2)) a 0 = mosaicState (tapeAt M t w) a 0 := by
          rw [P874.requestState_eq hc, P874.requestState_eq (hc'.trans (congrArg some h3))]
          unfold P874.stateAt P874.start
          simp only [ite_true]
          exact congrArg (fun o : Option ℕ => some (PeelState.mk c.disk
            (frameAt c.disk.boundary c.sourceIndex (c.disk.boundary.idxOf (o.getD c.active))))) h4
        refine hsame ?_ hf
        simp only [readMosaicPiece, MosaicRequest.address, conv, t1, h0, hs]
    · have hN : Needs (tapeAt M t w) P q m a (requestStep (tapeAt M t w) P q m a s - 1) i (.terminal a s) :=
        ⟨hi, ⟨by rintro ⟨_, _, h⟩; (cases h), fun a h => by cases h⟩, .inl ⟨rfl, Nat.sub_lt (Nat.pos_of_ne_zero h0) one_pos⟩⟩
      have s1 : mosaicState (tapeAt M t (w.1, v.2)) a _ = _ := state_need A H hN (j := requestStep (tapeAt M t w) P q m a s) (by omega)
      refine hsame ?_ hf
      simp only [readMosaicPiece, MosaicRequest.address, conv, t1, s1]
  | bridge a ε =>
    refine hsame ?_ (by rw [request_eq]; exact hfr (by rintro ⟨_, _, h⟩; cases h) (by rintro ⟨_, h⟩; cases h))
    cases hj : mosaicJump (tapeAt M t w) a P ε false (m.2[i]?.getD 0) with
    | none => simp [readMosaicPiece, MosaicRequest.address, hj, MosaicPiece.Valid] at hv
    | some je =>
      obtain ⟨j, e⟩ := je
      obtain ⟨h1, h2⟩ := jump_need A H hi rfl hj (by simp only [readMosaicPiece, MosaicRequest.address, hj])
      have h1 : mosaicJump (tapeAt M t (w.1, v.2)) a P ε false (m.2[i]?.getD 0) = some (j, e) := h1
      have h2 : mosaicState (tapeAt M t (w.1, v.2)) a j = mosaicState (tapeAt M t w) a j := h2
      simp only [readMosaicPiece, MosaicRequest.address, conv, hj, h1, h2]
  | face a ε =>
    refine hsame ?_ (by rw [request_eq]; exact hfr (by rintro ⟨_, _, h⟩; cases h) (by rintro ⟨_, h⟩; cases h))
    cases hj : mosaicJump (tapeAt M t w) a P ε true (m.2[i]?.getD 0) with
    | none => simp [readMosaicPiece, MosaicRequest.address, hj, MosaicPiece.Valid] at hv
    | some je =>
      obtain ⟨j, e⟩ := je
      obtain ⟨h1, h2⟩ := jump_need A H hi rfl hj (by simp only [readMosaicPiece, MosaicRequest.address, hj])
      have h1 : mosaicJump (tapeAt M t (w.1, v.2)) a P ε true (m.2[i]?.getD 0) = some (j, e) := h1
      have h2 : mosaicState (tapeAt M t (w.1, v.2)) a j = mosaicState (tapeAt M t w) a j := h2
      simp only [readMosaicPiece, MosaicRequest.address, conv, hj, h1, h2]
  | chunk a ε s u =>
    refine hsame ?_ (by rw [request_eq]; exact hfr (by rintro ⟨_, _, h⟩; cases h) (by rintro ⟨_, h⟩; cases h))
    cases hj : mosaicJump (tapeAt M t w) a P ε true (m.2[i]?.getD 0) with
    | none => simp [readMosaicPiece, MosaicRequest.address, hj, MosaicPiece.Valid] at hv
    | some je =>
      obtain ⟨j, e⟩ := je
      obtain ⟨h1, h2⟩ := jump_need A H hi rfl hj (by simp only [readMosaicPiece, MosaicRequest.address, hj])
      have h1 : mosaicJump (tapeAt M t (w.1, v.2)) a P ε true (m.2[i]?.getD 0) = some (j, e) := h1
      have h2 : mosaicState (tapeAt M t (w.1, v.2)) a j = mosaicState (tapeAt M t w) a j := h2
      simp only [readMosaicPiece, MosaicRequest.address, conv, hj, h1, h2]

end CriticalFK.P1404
