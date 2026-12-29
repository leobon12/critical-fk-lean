import CriticalFK.P1648Places
import CriticalFK.P1798Rim
import CriticalFK.P1480Side
import CriticalFK.P1480Limit
import CriticalFK.P1646
import CriticalFK.P1376Kid
import CriticalFK.P2217Turn

/-! P2220, part 1: one finite step. A new slot of a face step at depth m lies on the ring over the outer base m or m+1 (`ring_slot`); a slot of the child lies over the base which the balance of the ring gives (`inner_slot`);
slots below all later lengths stay (`stay`); a slot above an earlier length was made in between (`made`). -/
set_option autoImplicit false
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2220
open I01 S08 P1798
open P1374 (request_fair)

section one
variable {k : ℕ} {x : FiniteSample k} {z : PeelState (ST1.representative x.1.1)} {e : PeelEvent (ST1.representative x.1.1)} {runs : List ℕ}

/-- The length of the side after a face step. -/
theorem face_len (hv : IsPeelEvent x z e) {i : Fin 2} (hs : e.step = .face (sg i) runs) :
    (e.after.frame.sideList (sg i)).length + 2 = (z.frame.sideList (sg i)).length + runs.length := by
  have h := hv.2.2.2.1
  rw [hs] at h
  simp only [lengthStep] at h
  split_ifs at h with h3
  have h4 := Option.some.inj h
  rw [sg_len, sg_len, ← h4]
  fin_cases i <;> simp [sg, P1311.sd, SideLengths.set, SideLengths.get] at h3 ⊢ <;> omega

/-- **A new slot lies on the ring**, over the outer base with (nearly) the number of its depth. -/
theorem ring_slot (hx : P872.Exact z.disk) (hv : IsPeelEvent x z e) {i : Fin 2} (hs : e.step = .face (sg i) runs) {H v : ℕ}
    (h1 : (z.frame.sideList (sg i)).length ≤ H) (h2 : (e.after.frame.sideList (sg i))[H]? = some v) :
    ∃ o < runs.length, (e.after.frame.sideList (sg i)).length ≤ o + H ∧ o + H ≤ (e.after.frame.sideList (sg i)).length + 1 ∧
      P1312.Lies (ST1.representative x.1.1) ((facePanel x z e).slice o (o + 1)) v := by
  have hlt := (List.getElem?_eq_some_iff.1 h2).1
  have hlen := face_len hv hs
  have hn : 2 ≤ runs.length := by omega
  have hF := P1172.event_face hv hs
  obtain ⟨ρ, -, R⟩ := P1646.face_ring hv.1.1 hs hF (P874.valid_pos hv.1)
  have hact := P1646.active_place hx hv hs hn
  have hq := hF.2.2.1
  have hbl := P656.boundary_length e.after.disk
  have hpz := P874.valid_pos hv.1
  have hw := hv.2.1
  set B := e.after.disk.boundary with hB
  set α := if sg i = .left then 0 else runs.length - 2 with hα
  have hαB : α < B.length := by rw [hα]; split_ifs <;> omega
  have hα' : B[α]? = some e.after.frame.active := by rw [hact, List.getElem?_eq_getElem hαB]; rfl
  obtain ⟨hL, hP, -⟩ := P1648.slot_place hw hα'
  obtain ⟨p, p1, p2⟩ := hP (sg i) H v h2
  have hpB := (List.getElem?_eq_some_iff.1 p1).1
  set m := (e.after.frame.sideList (sg i)).length - H with hm
  have hsl : (e.after.frame.sideList (sg i)).length ≤ e.after.frame.left.length + e.after.frame.right.length := by
    fin_cases i <;> simp [sg, SlotFrame.sideList]
  -- the rank of the outer base
  have hL' : B.length = _ := hL
  have hm0 : 0 < m := by omega
  have hmc : ((m : ℕ) : ℤ) = ((e.after.frame.sideList (sg i)).length : ℤ) - H := by omega
  obtain ⟨r, r0, r1, r2⟩ : ∃ r, 0 < r ∧ r < runs.length ∧ p = r - 1 ∧ (if sg i = .left then r = m + 1 else r + m + 1 = runs.length) := by
    rw [← hmc] at p2
    by_cases h4 : sg i = .left
    · have e1 : P1648.sg (sg i) = -1 := by rw [h4]; rfl
      rw [e1] at p2
      have e2 : α = 0 := ite_eq_left h4
      refine ⟨m + 1, by omega, by omega, by omega, by rw [ite_eq_left h4]⟩
    · have e1 : P1648.sg (sg i) = 1 := by cases h5 : sg i <;> simp_all [P1648.sg]
      rw [e1] at p2
      have e2 : α = runs.length - 2 := ite_eq_right h4
      refine ⟨runs.length - 1 - m, by omega, by omega, by omega, by rw [ite_eq_right h4]; omega⟩
  obtain ⟨R', S', hR, -, hb, -, -, hf, -⟩ := R.ex
  obtain ⟨t, t1, t2⟩ := hR.surj r r1
  have hbase := hb t t1
  have hlab := hf t t1
  rw [t2] at hbase hlab
  rw [ite_eq_right r0.ne', ← r2.1, p1] at hlab
  have hlt' : (facePanel x z e).baseIndex t < runs.length := by
    rw [hbase]; cases h7 : (!decide (sg i = F14.Side.left)) <;> simp <;> omega
  have hbm : (facePanel x z e).baseIndex t = m ∨ (facePanel x z e).baseIndex t = m + 1 := by
    have h3 := r2.2
    rw [hbase]
    by_cases h4 : sg i = .left
    · rw [ite_eq_left h4] at h3; rw [ite_eq_right (by simp [h4])]; exact .inr h3
    · rw [ite_eq_right h4] at h3; rw [ite_eq_left (by simp [h4])]; omega
  exact ⟨_, hlt', by omega, by omega, P1312.panel_label hx le_rfl (Nat.lt_succ_self _) hlab⟩

/-- **A slot of the child**, over the outer base which the balance gives. -/
theorem inner_slot (hx : P872.Exact z.disk) (hv : IsPeelEvent x z e) {s : F14.Side} (hs : e.step = .face s runs) {E : ℝ}
    (hb : ∀ lo hi : ℕ, lo ≤ hi → hi ≤ runs.length → |((((runs.drop lo).take (hi - lo)).sum : ℕ) : ℝ) - ((hi : ℝ) - lo)| ≤ E)
    {ι v : ℕ} (h0 : 0 < ι) (h1 : e.child.boundary[ι]? = some v) :
    ∃ o < runs.length, |(o : ℝ) - (if s = .left then (runs.length : ℝ) - ι else ι)| ≤ 2 * E + 1 ∧
      P1312.Lies (ST1.representative x.1.1) ((facePanel x z e).slice o (o + 1)) v := by
  have hip : ι < e.child.filling.1 := by
    have := (List.getElem?_eq_some_iff.1 h1).1
    rwa [P656.boundary_length] at this
  obtain ⟨o, ho, hov, hl⟩ := P1480.slot_over hx hv hs hip h1
  have hsum : runs.sum = e.child.filling.1 := (P1172.event_face hv hs).2.1
  rw [Nat.mod_eq_of_lt (by omega)] at hov
  have hr : ((e.child.filling.1 - ι : ℕ) : ℝ) = (e.child.filling.1 : ℝ) - ι := Nat.cast_sub hip.le
  have b0 := hb 0 runs.length (Nat.zero_le _) le_rfl
  simp only [List.drop_zero, Nat.sub_zero, List.take_length, Nat.cast_zero, sub_zero, hsum] at b0
  rw [abs_sub_comm] at b0
  refine ⟨o, ho, ?_, hl⟩
  by_cases h : s = .left
  · rw [ite_eq_left h]
    simp only [P1480.Over, h, ite_true] at hov
    have b1 := hb 0 o (Nat.zero_le _) ho.le
    have b2 := hb 0 (o + 1) (Nat.zero_le _) ho
    simp only [List.drop_zero, Nat.sub_zero, Nat.cast_zero, sub_zero] at b1 b2
    have := P1480.over_close (left := true) (p := (e.child.filling.1 : ℝ)) (i := (ι : ℝ)) (o := (o : ℝ)) (A := ((runs.take o).sum : ℕ)) (B := ((runs.take (o+1)).sum : ℕ)) b0
      (by simpa using b1) (by simpa using b2) (by rw [← hr]; exact_mod_cast hov.1) (by rw [← hr]; exact_mod_cast hov.2.le)
    simpa using this
  · rw [ite_eq_right h]
    simp only [P1480.Over, h, ite_false] at hov
    have b1 := hb (o + 1) runs.length ho le_rfl
    have b2 := hb o runs.length ho.le le_rfl
    rw [List.take_of_length_le (by simp)] at b1 b2
    have := P1480.over_close (left := false) (p := (e.child.filling.1 : ℝ)) (i := (ι : ℝ)) (o := (o : ℝ)) (A := ((runs.drop (o+1)).sum : ℕ)) (B := ((runs.drop o).sum : ℕ)) b0
      (by simp only [Bool.false_eq_true, ite_false]; convert b1 using 2; push_cast; ring) (by simpa using b2)
      (by rw [← hr]; exact_mod_cast hov.1) (by rw [← hr]; exact_mod_cast hov.2.le)
    simpa using this
end one

variable {x : PalmSample} {a : S12.Address} {i : Fin 2}

abbrev ln (x : PalmSample) (a : S12.Address) (l : ℕ) (i : Fin 2) : ℕ := P1311.sd (P1311.fs x a l) i

theorem side_len {l : ℕ} {z} (h : requestState x a l = some z) : (z.frame.sideList (sg i)).length = ln x a l i := by rw [sg_len, state_len h]

/-- The step before a state. -/
theorem step_ex {l l' : ℕ} (h : l < l') {w} (hw : requestState x a l' = some w) : ∃ z e, requestState x a l = some z ∧ (requestTrace x a)[l]? = some e ∧ requestState x a (l + 1) = some e.after := by
  cases hc : finiteCaller x a with
  | none => simp [requestState, hc] at hw
  | some c =>
    simp only [requestState, hc, Option.bind_eq_bind, Option.bind_some, (Nat.zero_le l |>.trans_lt h).ne', ite_false] at hw
    obtain ⟨e, he, -⟩ := Option.map_eq_some_iff.1 hw
    have h1 := (List.getElem?_eq_some_iff.1 he).1
    have h2 : (requestTrace x a)[l]? = some ((callerTrace x.2.1 c)[l]'(by omega)) := by
      simp only [requestTrace, hc, Option.map_some, Option.getD_some]
      exact List.getElem?_eq_getElem (by omega)
    obtain ⟨z, hz⟩ := state_ex h2
    exact ⟨z, _, hz, h2, state_next h2⟩

/-- **Slots below all later lengths stay.** -/
theorem stay {H l : ℕ} {z} (hz : requestState x a l = some z) {l' : ℕ} (hl : l ≤ l') : ∀ {w}, requestState x a l' = some w → (∀ q, l ≤ q → q ≤ l' → H < ln x a q i) →
    (w.frame.sideList (sg i))[H]? = (z.frame.sideList (sg i))[H]? := by
  induction l', hl using Nat.le_induction with
  | base => intro w hw _; cases hz.symm.trans hw; rfl
  | succ l' hl ih =>
    intro w hw hk
    obtain ⟨y, e, h1, h2, h3⟩ := step_ex (Nat.lt_succ_self l') hw
    cases h3.symm.trans hw
    rw [← ih h1 fun q q1 q2 => hk q q1 (by omega)]
    refine P961.applySlot_get (request_fair h1 h2).1.2.2.1 (sg i) H ?_ ?_
    · rw [side_len hw]; exact hk _ (by omega) le_rfl
    · rw [side_len h1]; exact hk _ hl (by omega)

/-- A step which makes a side longer is a face on this side. -/
theorem face_of {b c : SideLengths} {s : F14.Step} (h : lengthStep b s = some c) (hl : P1311.sd b i < P1311.sd c i) : ∃ runs, s = .face (sg i) runs := by
  cases s with
  | bridge s j =>
    simp only [lengthStep] at h
    split_ifs at h with h1
    cases h
    cases s <;> fin_cases i <;> simp [P1311.sd, SideLengths.set, SideLengths.get] at hl h1 <;> omega
  | face s runs =>
    simp only [lengthStep] at h
    split_ifs at h with h1
    cases h
    cases s <;> fin_cases i <;> simp [P1311.sd, SideLengths.set, SideLengths.get, sg] at hl h1 ⊢

/-- **A slot above an earlier length was made in between**, so its edge was taken off in between. -/
theorem made {H l l' v : ℕ} (hl : l < l') {w} (hw : requestState x a l' = some w) (h1 : ln x a l i ≤ H) (h2 : (w.frame.sideList (sg i))[H]? = some v) :
    P1312.Lies (ST1.representative x.2.1.1.1) (exploredCell x a l l') v := by
  have hlt := (List.getElem?_eq_some_iff.1 h2).1
  rw [side_len hw] at hlt
  -- the last step with a side not above H
  obtain ⟨q, ⟨q1, q2, q3⟩, q4⟩ : ∃ q, (l ≤ q ∧ q < l' ∧ ln x a q i ≤ H) ∧ ∀ r, q < r → r ≤ l' → H < ln x a r i := by
    let Q : ℕ → Prop := fun q => l ≤ q ∧ q < l' ∧ ln x a q i ≤ H
    have hs : Q (Nat.findGreatest Q l') := Nat.findGreatest_spec (P := Q) hl.le ⟨le_rfl, hl, h1⟩
    obtain ⟨s1, s2, s3⟩ := hs
    refine ⟨Nat.findGreatest Q l', ⟨s1, s2, s3⟩, fun r r1 r2 => ?_⟩
    by_contra hn
    rcases r2.lt_or_eq with h | h
    · have hr : Q r := ⟨s1.trans r1.le, h, not_lt.1 hn⟩
      exact Nat.findGreatest_is_greatest r1 r2 hr
    · exact hn (h ▸ hlt)
  obtain ⟨y, e, k1, k2, k3⟩ := step_ex q2 hw
  obtain ⟨hv, hx, -⟩ := request_fair k1 k2
  have h5 := q4 (q + 1) (Nat.lt_succ_self q) q2
  have hst := hv.2.2.2.1
  rw [state_len k1, state_len k3] at hst
  obtain ⟨runs, hs⟩ := face_of (i := i) hst (q3.trans_lt h5)
  have h6 : (e.after.frame.sideList (sg i))[H]? = some v := by rw [← h2]; exact (stay k3 q2 hw fun r r1 r2 => q4 r r1 r2).symm
  obtain ⟨o, o1, -, -, o4⟩ := ring_slot hx hv hs (by rw [side_len k1]; exact q3) h6
  intro b hb p hp
  refine ⟨q, e, q1, q2, k2, .inr ⟨y, k1, ?_⟩⟩
  unfold exposedOperation
  rw [hs]
  refine .inl (P1480.slice_mono (Nat.zero_le _) ?_ (o4 b hb hp))
  obtain ⟨-, -, h7, -⟩ := P1351.panel_face hs hv
  rw [h7]; exact o1

/-- **The highest slot of a side meets the active slot.** -/
theorem top_meets {l : ℕ} {z} (hz : requestState x a l = some z) (hV : P1376.Vert z.disk) (hx : P872.Exact z.disk) (hv : z.Valid) {v : ℕ} (h0 : 0 < ln x a l i)
    (h : (z.frame.sideList (sg i))[ln x a l i - 1]? = some v) : P1376.Meet (ST1.representative x.2.1.1.1) v z.frame.active := by
  have hl := side_len (i := i) hz
  obtain ⟨xs, u, hu⟩ : ∃ xs u, z.frame.sideList (sg i) = xs ++ [u] :=
    ⟨_, _, (List.dropLast_append_getLast (List.ne_nil_of_length_pos (hl ▸ h0))).symm⟩
  have hxs : ln x a l i - 1 = xs.length := by rw [← hl, hu]; simp
  rw [hxs, hu, List.getElem?_append_right le_rfl] at h
  simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at h
  subst h
  have hr := P1376.slots_reverse z.frame
  fin_cases i
  · change z.frame.left = _ at hu
    exact (P1376.slots_meet hv hx hV (A := z.frame.right) (B := xs.reverse ++ [z.frame.target]) (by rw [hr, hu]; simp)).symm
  · change z.frame.right = _ at hu
    exact P1376.slots_meet hv hx hV (A := xs) (B := z.frame.left.reverse ++ [z.frame.target]) (by rw [hr, hu]; simp)

end CriticalFK.P2220
