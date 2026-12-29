import CriticalFK.P2128Ring
import CriticalFK.P799Boundary
import CriticalFK.P1646

/-! P2128: the slots of a state, seen from the active one (`stk`), before and after one step: a bridge takes off some of them, a face puts new ones in the place of the active slot. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2128
open I01 S03 S08 P490 P656 P659 P2127 P872

/-- The slots on the side s, from the active one outwards. -/
def stk (b : SlotFrame) (s : F14.Side) : List ℕ := b.active :: (b.sideList s).reverse

/-- The label of a side. -/
def lb {n : ℕ+} {M : ST1.Decorated n} (d : TutteSide M) : ℕ := sideNumber d
theorem lb_inj {n : ℕ+} {M : ST1.Decorated n} {d d' : TutteSide M} (h : lb d = lb d') : d = d' := sideNumber_injective h

theorem stk_zero (b : SlotFrame) (s) : (stk b s)[0]? = some b.active := rfl
theorem stk_succ (b : SlotFrame) (s) (n : ℕ) : (stk b s)[n+1]? = (b.sideList s).reverse[n]? := rfl

/-- In a list seen from its end. -/
theorem rev_get (L : List ℕ) (i : ℕ) (h : i < L.length) : L.reverse[i]? = L[L.length - 1 - i]? := by
  rw [List.getElem?_reverse h]

section one
variable {k : ℕ} {x : FiniteSample k} {z : PeelState (ST1.representative x.1.1)} {e : PeelEvent (ST1.representative x.1.1)} {s : F14.Side}

theorem bridge_stk {j : ℕ} (h : IsPeelEvent x z e) (hs : e.step = .bridge s j) :
    j + 2 ≤ (z.frame.sideList s).length ∧ stk e.after.frame s = (stk z.frame s).drop (j+2) ∧
      e.after.frame.sideList s.other = z.frame.sideList s.other ∧ e.child.filling.1 = j ∧
      ∃ d, sideNumber (z.disk.dart d) = z.frame.active ∧ (stk z.frame s)[j+1]? = some (sideNumber (z.disk.dart (diskFlip z.disk.filling.2 d))) := by
  obtain ⟨-, -, happ, -, hm⟩ := h
  rw [hs] at hm
  cases hi : e.instruction with
  | face => rw [hi] at hm; exact hm.elim
  | bridge s' j' p =>
  rw [hi] at hm happ
  obtain ⟨rfl, rfl, hj, -, d, hd, hd'⟩ := hm
  simp only [applySlot, P160.bridge_eq] at happ
  split_ifs at happ with h1 h2
  obtain ⟨u, hu, happ⟩ := Option.bind_eq_some_iff.1 happ
  obtain ⟨a, ha, happ⟩ := Option.bind_eq_some_iff.1 happ
  split_ifs at happ with h3
  have hf := Option.some.inj happ
  obtain ⟨rfl, -, -⟩ := h3
  set L := z.frame.sideList s with hL
  have e1 : e.after.frame.sideList s = L.take (L.length - j - 2) := by rw [← hf]; cases s <;> rfl
  have e2 : e.after.frame.active = a := by rw [← hf]; cases s <;> rfl
  have e3 : e.after.frame.sideList s.other = z.frame.sideList s.other := by rw [← hf]; cases s <;> rfl
  refine ⟨h2, ?_, e3, hj.symm, d, hd, ?_⟩
  · unfold stk
    rw [e1, e2, List.drop_succ_cons, ← hL]
    refine List.ext_getElem? fun n => ?_
    rw [List.getElem?_drop]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [List.getElem?_cons_zero, Nat.add_zero, rev_get _ _ (by omega), show L.length - 1 - (j+1) = L.length - j - 2 by omega, ha]
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      rw [Nat.succ_eq_add_one, List.getElem?_cons_succ]
      rcases Nat.lt_or_ge n (L.length - j - 2) with h | h
      · rw [rev_get _ _ (by rw [List.length_take]; omega), rev_get _ _ (by omega), List.length_take, List.getElem?_take_of_lt (by omega)]
        congr 1; omega
      · rw [List.getElem?_eq_none (by rw [List.length_reverse, List.length_take]; omega), List.getElem?_eq_none (by rw [List.length_reverse]; omega)]
  · rw [stk_succ, ← hL, rev_get _ _ (by omega), show L.length - 1 - j = L.length - j - 1 by omega, hu, hd']

/-- The slots which a bridge hands to its child. -/
theorem bridge_child {j : ℕ} (h : IsPeelEvent x z e) (hs : e.step = .bridge s j) {i : ℕ} (hi : i < j) {a} (ha : boundaryDart e.child.filling.2 i = some a) :
    (stk z.frame s)[if s = .left then i + 1 else j - i]? = some (sideNumber (e.child.dart a)) := by
  obtain ⟨h1, -, -, h2, -⟩ := bridge_stk h hs
  have h3 := P799.bridgeBoundaries_of k x z e h s j hs
  have h4 := boundary_get_eq e.child (by omega : i < e.child.filling.1) ha
  rw [h3] at h4
  unfold P799.bridgeList at h4
  set L := z.frame.sideList s with hL
  cases s with
  | left =>
    rw [ite_eq_left rfl, stk_succ, ← hL, ← h4]
    rw [rev_get _ _ (by omega), rev_get _ _ (by rw [List.length_drop]; omega), List.getElem?_drop, List.length_drop]
    congr 1; omega
  | right =>
    rw [ite_eq_right (by simp), show j - i = (j - i - 1) + 1 by omega, stk_succ, ← hL, ← h4, rev_get _ _ (by omega)]
    dsimp only
    rw [List.getElem?_drop]
    congr 1; omega

theorem face_stk {runs : List ℕ} (h : IsPeelEvent x z e) (hs : e.step = .face s runs) :
    ∃ R : List ℕ, R.length + 1 = runs.length ∧ stk e.after.frame s = R ++ (stk z.frame s).drop 1 ∧
      e.after.frame.sideList s.other = z.frame.sideList s.other := by
  have hF := P1172.event_face h hs
  obtain ⟨-, -, happ, -, hm⟩ := h
  rw [hs] at hm
  cases hi : e.instruction with
  | bridge => rw [hi] at hm; exact hm.elim
  | face s' d rep c =>
  rw [hi] at hm happ
  obtain ⟨rfl, rfl, -, -, -⟩ := hm
  simp only [applySlot, P160.face_eq] at happ
  set L := z.frame.sideList s with hL
  split_ifs at happ with h1 h2 h3 h4
  · obtain ⟨a, ha, happ⟩ := Option.bind_eq_some_iff.1 happ
    split_ifs at happ
    have hf := Option.some.inj happ
    refine ⟨[], by simp [h2], ?_, by rw [← hf]; cases s <;> rfl⟩
    have e1 : e.after.frame.sideList s = L.dropLast := by rw [← hf]; cases s <;> rfl
    have e2 : e.after.frame.active = a := by rw [← hf]; cases s <;> rfl
    unfold stk
    rw [e1, e2, List.nil_append, List.drop_succ_cons, List.drop_zero, ← hL]
    obtain ⟨L', hL'⟩ : ∃ L', L = L' ++ [a] := ⟨_, (List.dropLast_append_getLast? a ha).symm⟩
    rw [hL']; simp
  · obtain ⟨a, ha, happ⟩ := Option.bind_eq_some_iff.1 happ
    have hf := Option.some.inj happ
    refine ⟨rep.reverse, by rw [List.length_reverse]; omega, ?_, by rw [← hf]; cases s <;> rfl⟩
    have e1 : e.after.frame.sideList s = L ++ rep.dropLast := by rw [← hf]; cases s <;> rfl
    have e2 : e.after.frame.active = a := by rw [← hf]; cases s <;> rfl
    unfold stk
    rw [e1, e2, List.drop_succ_cons, List.drop_zero, ← hL]
    obtain ⟨L', hL'⟩ : ∃ L', rep = L' ++ [a] := ⟨_, (List.dropLast_append_getLast? a ha).symm⟩
    rw [hL']; simp

/-- The new slots of a face, read from the survivor. -/
theorem face_new {runs : List ℕ} (hx : Exact z.disk) (h : IsPeelEvent x z e) (hs : e.step = .face s runs) {m : ℕ} (hm : m + 1 < runs.length) :
    (stk e.after.frame s)[m]? = e.after.disk.boundary[if s = .left then m else runs.length - 2 - m]? := by
  have hact := P1646.active_place hx h hs (by omega)
  obtain ⟨R, hR, hst, -⟩ := face_stk h hs
  have hlen : runs.length ≤ (e.after.frame.sideList s).length + 2 := by
    have := congrArg List.length hst
    simp only [stk, List.length_cons, List.length_reverse, List.length_append, List.length_drop] at this
    omega
  obtain ⟨i, hi⟩ := valid_frameRim h.2.1
  have hnd := boundary_nodup _ h.2.1.1
  set B := e.after.disk.boundary
  set b := e.after.frame
  have hN : B.length = b.left.length + b.right.length + 2 := by
    rw [← List.length_rotate (l := B) (n := i), hi]; simp [frameRim]; omega
  have get (n : ℕ) (hn : n < B.length) : (frameRim b)[n]? = B[(n+i) % B.length]? := by rw [← hi, List.getElem?_rotate hn]
  have h0 : b.active = B[(0+i) % B.length]'(Nat.mod_lt _ (by omega)) := by
    have := get 0 (by omega)
    rw [List.getElem?_eq_getElem (Nat.mod_lt _ (by omega))] at this
    exact Option.some.inj this
  have hq : (if s = .left then 0 else runs.length - 2) < B.length := by
    split_ifs
    · omega
    · cases s <;> simp only [SlotFrame.sideList] at hlen <;> omega
  rw [List.getElem?_eq_getElem hq, Option.getD_some, h0] at hact
  have hrot : i % B.length = if s = .left then 0 else runs.length - 2 := by
    have := (hnd.getElem_inj_iff).1 hact
    rwa [Nat.zero_add] at this
  cases s with
  | left =>
    rw [ite_eq_left rfl] at hrot ⊢
    simp only [SlotFrame.sideList] at hlen
    have h1 := get m (by omega)
    rw [Nat.add_mod, hrot, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)] at h1
    rw [← h1]
    unfold stk frameRim
    rw [← List.cons_append, List.getElem?_append_left (by simp [SlotFrame.sideList]; omega)]
    rfl
  | right =>
    rw [ite_eq_right (by simp)] at hrot ⊢
    simp only [SlotFrame.sideList] at hlen
    rcases Nat.eq_zero_or_pos m with rfl | h0'
    · rw [stk_zero, h0, Nat.zero_add, ← List.getElem?_eq_getElem, hrot, Nat.sub_zero]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0'.ne'
      rw [Nat.succ_eq_add_one, stk_succ, rev_get _ _ (by simp only [SlotFrame.sideList]; omega)]
      simp only [SlotFrame.sideList]
      have h1 := get (B.length - (m+1)) (by omega)
      rw [Nat.add_mod, hrot, Nat.mod_eq_of_lt (by omega : B.length - (m+1) < _), show B.length - (m+1) + (runs.length - 2) = (runs.length - 2 - (m+1)) + B.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h1
      rw [← h1]
      unfold frameRim
      rw [show B.length - (m+1) = (b.left.length + (b.right.length - 1 - m) + 1) + 1 by omega, List.getElem?_cons_succ,
        List.getElem?_append_right (by rw [List.length_reverse]; omega), List.length_reverse,
        show b.left.length + (b.right.length - 1 - m) + 1 - b.left.length = (b.right.length - 1 - m) + 1 by omega, List.getElem?_cons_succ]
end one
end CriticalFK.P2128
#print axioms CriticalFK.P2128.face_new
#print axioms CriticalFK.P2128.bridge_stk
#print axioms CriticalFK.P2128.bridge_child
