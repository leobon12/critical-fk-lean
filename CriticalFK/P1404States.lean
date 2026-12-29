import CriticalFK.P1404Disk
import CriticalFK.P1404Soft

/-! P1404: states, jumps and step numbers of the needed callers do not change with the private seeds. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1404
open I01 S03 P873 P872 P865

variable {x : PalmSample} {P : ℝ} {q : MosaicRequests} {m : MosaicMarks}

theorem Needs.caller (A : Alive x P q m) {n l i r} (h : Needs x P q m n l i r) : ∃ c, mosaicCaller x n = Option.some c := by
  obtain ⟨c, hc, -⟩ := h.core_sub A
  exact ⟨c, hc⟩

section
variable {u : Seeds} (A : Alive x P q m) (H : Hidden x P q m u)
include A H

theorem trace_need {n : S12.Address} {l i r} (hN : Needs x P q m n l i r) :
    (mosaicTrace (P1302.setTape x u) n).take (l+1) = (mosaicTrace x n).take (l+1) := by
  obtain ⟨c, hc⟩ := hN.caller A
  exact trace_agree A H hN hc ((caller_agree A H n hN).trans hc)

theorem state_need {n : S12.Address} {l i r} (hN : Needs x P q m n l i r) {j : ℕ} (hj : j ≤ l + 1) :
    mosaicState (P1302.setTape x u) n j = mosaicState x n j := by
  obtain ⟨c, hc⟩ := hN.caller A
  have hc' := (caller_agree A H n hN).trans hc
  rw [P874.requestState_eq hc, P874.requestState_eq hc']
  have ht := trace_need A H hN
  unfold P874.stateAt
  split_ifs with h0
  · refine congrArg some ?_
    unfold P874.start
    rw [(target_agree A H hN hc).2]
    rfl
  · have h1 := congrArg (·[j-1]?) ht
    have h2 : j - 1 < l + 1 := by omega
    refine congrArg (Option.map (PeelEvent.after (M := ST1.representative x.2.1.1.1))) ?_
    exact (List.getElem?_take_of_lt h2).symm.trans (h1.trans (List.getElem?_take_of_lt h2))

theorem event_need {n : S12.Address} {l i r} (hN : Needs x P q m n l i r) {j : ℕ} (hj : j ≤ l) :
    (mosaicTrace (P1302.setTape x u) n)[j]? = (mosaicTrace x n)[j]? := by
  have h1 := congrArg (·[j]?) (trace_need A H hN)
  have h2 : j < l + 1 := by omega
  exact (List.getElem?_take_of_lt h2).symm.trans (h1.trans (List.getElem?_take_of_lt h2))

theorem index_need {n : S12.Address} {l i r} (hN : Needs x P q m n l i r) {K : ℝ} {ε : ℚ} {f : Bool} {k : ℕ}
    (h : (mosaicJumpIndices x n K ε f)[k]? = some l) : (mosaicJumpIndices (P1302.setTape x u) n K ε f)[k]? = some l :=
  pick_prefix (A := PeelEvent (ST1.representative x.2.1.1.1)) (fun o => match (o.map (·.step) : Option F14.Step) with
      | some (.bridge _ j) => !f ∧ (ε:ℝ) * K < j
      | some (.face _ runs) => f ∧ (ε:ℝ) * K < max runs.length runs.sum
      | none => false) (trace_need A H hN) (hN.some A) h

omit H in
/-- The jump of a request is needed by it. -/
theorem jump_needs {i r} (hi : q[i]? = some r) (hr : r.isJump = true) :
    designatedStep x P q m r.address i = some (readMosaicPiece x P q m i r).first ∧
      Needs x P q m r.address (readMosaicPiece x P q m i r).first i r := by
  have hv := A.valid i r hi
  have hp : Plain r := by 
    refine ⟨?_, ?_⟩
    · rintro ⟨_, _, rfl⟩; cases hr
    · rintro a rfl; cases hr
  obtain ⟨c, hc⟩ := caller_of hv hp.1
  obtain ⟨e, z, -, -, hl, -⟩ := jump_read hc hr rfl hv
  have h1 := (jump_step hi hr hv).1
  rw [firstAt_eq hi] at h1
  exact ⟨h1, hi, hp, .inl ⟨rfl, by rw [hl]; omega⟩⟩

theorem designated_need {a : S12.Address} {j : ℕ} (h : (designatedStep x P q m a j).isSome) :
    designatedStep (P1302.setTape x u) P q m a j = designatedStep x P q m a j := by
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 h
  have key : ∀ r ε f, q[j]? = some r → r.isJump = true → r.address = a →
      designatedStep x P q m a j = (mosaicJumpIndices x a P ε f)[m.2[j]?.getD 0]? →
      (mosaicJumpIndices (P1302.setTape x u) a P ε f)[m.2[j]?.getD 0]? = some l := by
    rintro r ε f hq hr rfl he
    obtain ⟨h1, h2⟩ := jump_needs A hq hr
    rw [hl] at h1
    rw [← Option.some.inj h1] at h2
    exact index_need A H h2 (he.symm.trans hl)
  rw [hl]
  cases hq : q[j]? with
  | none => simp [designatedStep, hq] at hl
  | some r =>
    cases r with
    | bridge b ε =>
      by_cases hb : b = a
      · have h1 : ∀ y : PalmSample, designatedStep y P q m a j = (mosaicJumpIndices y a P ε false)[m.2[j]?.getD 0]? := by
          intro y
          simp only [designatedStep, hq, hb, ite_true]
        exact (h1 _).trans (key _ ε false hq rfl hb (h1 x))
      · simp [designatedStep, hq, hb] at hl
    | face b ε =>
      by_cases hb : b = a
      · have h1 : ∀ y : PalmSample, designatedStep y P q m a j = (mosaicJumpIndices y a P ε true)[m.2[j]?.getD 0]? := by
          intro y
          simp only [designatedStep, hq, hb, ite_true]
        exact (h1 _).trans (key _ ε true hq rfl hb (h1 x))
      · simp [designatedStep, hq, hb] at hl
    | chunk b ε s r =>
      by_cases hb : b = a
      · have h1 : ∀ y : PalmSample, designatedStep y P q m a j = (mosaicJumpIndices y a P ε true)[m.2[j]?.getD 0]? := by
          intro y
          simp only [designatedStep, hq, hb, ite_true]
        exact (h1 _).trans (key _ ε true hq rfl hb (h1 x))
      · simp [designatedStep, hq, hb] at hl
    | _ => simp [designatedStep, hq] at hl

theorem time_need {a : S12.Address} {t : MosaicTime} (h : ValidTime x P q m a t) :
    ValidTime (P1302.setTape x u) P q m a t ∧ requestStep (P1302.setTape x u) P q m a t = requestStep x P q m a t := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨⟨h1, h2, fun i hi => by rw [designated_need A H (h3 i hi)]; exact h3 i hi⟩, ?_⟩
  cases t with
  | stop => exact absurd rfl h2
  | beforeJump i => simp only [requestStep, designated_need A H (h3 i (.inl rfl))]
  | afterJump i => simp only [requestStep, designated_need A H (h3 i (.inr rfl))]
  | _ => rfl

/-- A jump and its two states. -/
theorem jump_need {i r} (hi : q[i]? = some r) (hr : r.isJump = true) {ε f k j e}
    (hj : mosaicJump x r.address P ε f k = some (j, e)) (hf : (readMosaicPiece x P q m i r).first = j) :
    mosaicJump (P1302.setTape x u) r.address P ε f k = some (j, e) ∧
      mosaicState (P1302.setTape x u) r.address j = mosaicState x r.address j := by
  obtain ⟨-, h2⟩ := jump_needs A hi hr
  rw [hf] at h2
  obtain ⟨j', h3, h⟩ := Option.bind_eq_some_iff.mp hj
  obtain ⟨e', h4, h⟩ := Option.bind_eq_some_iff.mp h
  cases Option.some.inj h
  refine ⟨?_, state_need A H h2 (by omega)⟩
  exact Option.bind_eq_some_iff.2 ⟨_, index_need A H h2 h3, Option.bind_eq_some_iff.2 ⟨e, (event_need A H h2 le_rfl).trans h4, rfl⟩⟩

end
end CriticalFK.P1404
