import CriticalFK.P965Moves
import CriticalFK.P1230Slots
import CriticalFK.P1514Finite
import CriticalFK.P1374

/-! P1649: slots of the frames along one caller: which are old, where the active slot was before. Most of this file is a copy
of `P1647Slots` (P1647), kept here so that later changes of that file do no harm. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1649
open I01 S08 S03 P799 P961 P965 P872

variable {x : PalmSample} {n : S12.Address} {c : FanCaller (ST1.representative x.2.1.1.1)}

theorem mem_sideLabels {b : SlotFrame} {s : F14.Side} {v d : ℕ} : (v, d) ∈ sideLabels b s ↔
    (d = 0 ∧ v = b.active) ∨ ∃ h, h + d = (b.sideList s).length ∧ (b.sideList s)[h]? = some v := by
  unfold sideLabels
  rw [List.mem_zipIdx_iff_getElem?]
  cases d with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq, true_and, add_zero]
    constructor
    · exact fun h => .inl h.symm
    · rintro (h | ⟨h, rfl, h1⟩)
      · exact h.symm
      · simp at h1
  | succ d =>
    simp only [List.getElem?_cons_succ, Nat.succ_ne_zero, false_and, false_or]
    constructor
    · intro h
      obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 h
      rw [List.length_reverse] at h1
      rw [List.getElem?_reverse h1] at h
      exact ⟨_, by omega, h⟩
    · rintro ⟨h, h1, h2⟩
      rw [List.getElem?_reverse (by omega), ← h2]
      congr 1; omega

theorem labels_sorted (b : SlotFrame) (s : F14.Side) (p : ℕ × ℕ → Bool) :
    ((sideLabels b s).filter p).Pairwise fun a b => a.2 < b.2 := by
  refine List.Pairwise.filter _ ?_
  unfold sideLabels
  rw [← List.pairwise_map (f := Prod.snd) (R := (· < ·)), List.zipIdx_map_snd]
  exact List.pairwise_lt_range'

section frame
variable {b : SlotFrame} (hb : b.Valid)
include hb

theorem active_side {s : F14.Side} {h v : ℕ} (h1 : (b.sideList s)[h]? = some v) : v ≠ b.active := by
  have hm := List.mem_of_getElem? h1
  have h3 := (List.nodup_cons.1 hb).2
  rw [List.nodup_append] at h3
  obtain ⟨h4, -, h6⟩ := h3
  rw [List.nodup_append] at h4
  cases s with
  | left => exact h4.2.2 v hm _ (by simp)
  | right => exact (h6 _ (List.mem_append_right _ (List.mem_singleton_self _)) v (List.mem_reverse.2 hm)).symm

theorem target_side {s : F14.Side} {h v : ℕ} (h1 : (b.sideList s)[h]? = some v) : v ≠ b.target := by
  have hm := List.mem_of_getElem? h1
  rintro rfl
  refine (List.nodup_cons.1 hb).1 ?_
  cases s <;> simp only [SlotFrame.sideList] at hm <;> simp [hm]

theorem target_active : b.target ≠ b.active := by
  intro h
  exact (List.nodup_cons.1 hb).1 (by rw [h]; simp)
end frame

theorem mem_boundary {z : PeelState (ST1.representative x.2.1.1.1)} (hz : z.Valid) {v : ℕ} : v ∈ z.disk.boundary ↔
    v = z.frame.active ∨ v = z.frame.target ∨ ∃ (s : F14.Side) (h : ℕ), (z.frame.sideList s)[h]? = some v := by
  obtain ⟨-, -, i, hi⟩ := hz
  rw [← List.mem_rotate (n := i), ← hi, List.mem_reverse]
  simp only [SlotFrame.slots, List.mem_cons, List.mem_append, List.mem_reverse, List.not_mem_nil, or_false]
  have e : (∃ (s : F14.Side) (h : ℕ), (z.frame.sideList s)[h]? = some v) ↔ v ∈ z.frame.left ∨ v ∈ z.frame.right := by
    simp only [← List.mem_iff_getElem?]
    constructor
    · rintro ⟨s, h⟩
      cases s
      · exact .inl h
      · exact .inr h
    · rintro (h | h)
      · exact ⟨.left, h⟩
      · exact ⟨.right, h⟩
  rw [e]
  tauto

section caller
variable (hc : mosaicCaller x n = some c)
include hc

theorem valid_state (h0 : 0 < (mosaicTrace x n).length) {l : ℕ} {z} (hz : mosaicState x n l = some z) : z.Valid := by
  have h1 := P1374.state_length (by rw [hz]; rfl)
  rcases h1.lt_or_eq with h2 | rfl
  · obtain ⟨z', hz', hv, -⟩ := step_data hc (List.getElem?_eq_getElem h2)
    cases hz.symm.trans hz'
    exact hv.1
  · obtain ⟨z', -, hv, -, -, h3⟩ := step_data hc (List.getElem?_eq_getElem (show (mosaicTrace x n).length - 1 < (mosaicTrace x n).length by omega))
    rw [show (mosaicTrace x n).length - 1 + 1 = (mosaicTrace x n).length by omega] at h3
    cases hz.symm.trans h3
    exact hv.2.1

theorem old_state {E : List ℕ} {l l' : ℕ} (hl : l ≤ l') {z w} (hz : mosaicState x n l = some z) (hw : mosaicState x n l' = some w)
    (h : OldBoundary E z.disk) : OldBoundary E w.disk := by
  induction l' generalizing w with
  | zero =>
    obtain rfl : l = 0 := by omega
    cases hz.symm.trans hw; exact h
  | succ k ih =>
    rcases hl.lt_or_eq with h1 | rfl
    · have h2 := P1374.state_length (by rw [hw]; rfl)
      obtain ⟨y, hy, hv, -, -, h3⟩ := step_data hc (List.getElem?_eq_getElem (show k < (mosaicTrace x n).length by omega))
      cases hw.symm.trans h3
      exact oldBoundary_after hv (ih (by omega) hy)
    · cases hz.symm.trans hw; exact h

theorem target_state {l : ℕ} {z w} (hz : mosaicState x n 0 = some z) (hw : mosaicState x n l = some w) :
    w.frame.target = z.frame.target := by
  induction l generalizing w with
  | zero => cases hz.symm.trans hw; rfl
  | succ k ih =>
    have h2 := P1374.state_length (by rw [hw]; rfl)
    obtain ⟨y, hy, hv, -, -, h3⟩ := step_data hc (List.getElem?_eq_getElem (show k < (mosaicTrace x n).length by omega))
    cases hw.symm.trans h3
    rw [← ih hy]
    have h4 := hv.2.2.1
    generalize (mosaicTrace x n)[k] = e at h4
    cases hi : e.instruction with
    | bridge s j p =>
      rw [hi] at h4
      change bridgeSlots _ _ _ _ = _ at h4
      rw [P160.bridge_eq] at h4
      split_ifs at h4
      obtain ⟨d, -, h4⟩ := Option.bind_eq_some_iff.1 h4
      obtain ⟨a, -, h4⟩ := Option.bind_eq_some_iff.1 h4
      split_ifs at h4
      rw [← Option.some.inj h4]; cases s <;> rfl
    | face s d xs e =>
      rw [hi] at h4
      change faceSlots _ _ _ _ _ = _ at h4
      rw [P160.face_eq] at h4
      split_ifs at h4
      · obtain ⟨a, -, h4⟩ := Option.bind_eq_some_iff.1 h4
        split_ifs at h4
        rw [← Option.some.inj h4]; cases s <;> rfl
      · obtain ⟨a, -, h4⟩ := Option.bind_eq_some_iff.1 h4
        rw [← Option.some.inj h4]; cases s <;> rfl

theorem active_gone {l l' : ℕ} (hl : l < l') {z w} (hz : mosaicState x n l = some z) (hw : mosaicState x n l' = some w) :
    z.frame.active ∉ w.disk.boundary := by
  have h2 := P1374.state_length (by rw [hw]; rfl)
  obtain ⟨y, hy, -, -, hs, h3⟩ := step_data hc (List.getElem?_eq_getElem (show l < (mosaicTrace x n).length by omega))
  cases hz.symm.trans hy
  intro h
  obtain ⟨i, -, d, -, hd⟩ := (P656.boundary_mem _).1 h
  exact hs.slot _ (.inr ((state_anti hc hl h3 hw).2 ⟨d, rfl⟩)) hd

/-- Entries of a side at a later state. -/
theorem side_old (h0 : 0 < (mosaicTrace x n).length) {l l' : ℕ} (hl : l ≤ l') {z w} (hz : mosaicState x n l = some z)
    (hw : mosaicState x n l' = some w) {s : F14.Side} {h v : ℕ} (hv : (w.frame.sideList s)[h]? = some v) :
    (v ∈ z.disk.boundary ↔ h < low x n l l' s) ∧ (h < low x n l l' s → (z.frame.sideList s)[h]? = some v) := by
  have hz' := valid_state hc h0 hz
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hl
  obtain ⟨-, h1, h2⟩ := survive hc hz (P874.valid_pos hz') hz'.1 d hw (P1374.state_length (by rw [hw]; rfl))
  obtain ⟨p, q⟩ := List.getElem?_eq_some_iff.1 hv
  have h3 := (h1 s).2 h p
  rw [q, lows_get] at h3
  exact ⟨h3, fun h4 => (h2 s h (by rw [lows_get]; exact h4)).symm.trans hv⟩

omit hc in
theorem low_le {l l' i : ℕ} (h1 : l ≤ i) (h2 : i ≤ l') (s : F14.Side) : low x n l l' s ≤ sideLen x n i s :=
  Nat.sInf_le ⟨i, h1, h2, rfl⟩

omit hc in
theorem sideLen_eq {l : ℕ} {z} (hz : mosaicState x n l = some z) (s : F14.Side) : sideLen x n l s = (z.frame.sideList s).length := by
  rw [sideLen, hz]; rfl

/-- Conversely an old entry below the least length is still there. -/
theorem side_new (h0 : 0 < (mosaicTrace x n).length) {l l' : ℕ} (hl : l ≤ l') {z w} (hz : mosaicState x n l = some z)
    (hw : mosaicState x n l' = some w) {s : F14.Side} {h v : ℕ} (hv : (z.frame.sideList s)[h]? = some v)
    (hh : h < low x n l l' s) : (w.frame.sideList s)[h]? = some v := by
  have h1 := low_le (x := x) (n := n) hl le_rfl s
  rw [sideLen_eq hw] at h1
  have h2 : (w.frame.sideList s)[h]? = some (w.frame.sideList s)[h] := List.getElem?_eq_getElem (by omega)
  rw [h2, ← hv]
  exact ((side_old hc h0 hl hz hw h2).2 hh).symm

/-- **An active slot which is old** was the entry of a side at the height where that side ends now. -/
theorem top_old (h0 : 0 < (mosaicTrace x n).length) {l l' : ℕ} (hl : l < l') {z w} (hz : mosaicState x n l = some z)
    (hw : mosaicState x n l' = some w) (ha : w.frame.active ∈ z.disk.boundary) :
    ∃ s, (z.frame.sideList s)[(w.frame.sideList s).length]? = some w.frame.active := by
  obtain ⟨k, rfl⟩ : ∃ k, l' = k + 1 := ⟨l' - 1, by omega⟩
  have h2 := P1374.state_length (by rw [hw]; rfl)
  obtain ⟨y, hy, hv, -, -, h3⟩ := step_data hc (List.getElem?_eq_getElem (show k < (mosaicTrace x n).length by omega))
  cases hw.symm.trans h3
  have key : ∀ s, (y.frame.sideList s)[((mosaicTrace x n)[k].after.frame.sideList s).length]? = some (mosaicTrace x n)[k].after.frame.active →
      ∃ s, (z.frame.sideList s)[((mosaicTrace x n)[k].after.frame.sideList s).length]? = some (mosaicTrace x n)[k].after.frame.active := by
    intro s hs
    have h5 := side_old hc h0 (show l ≤ k by omega) hz hy hs
    exact ⟨s, h5.2 (h5.1.1 ha)⟩
  have hzv := valid_state hc h0 hz
  have hyo := old_state hc (show l ≤ k by omega) hz hy (oldBoundary_of_subset hzv.1 fun _ h => h)
  generalize (mosaicTrace x n)[k] = e at *
  have h4 := hv.2.2.1
  have h5 := hv.2.2.2.2
  rcases e with ⟨st, ins, C, W⟩
  cases ins with
  | bridge s j p =>
    change bridgeSlots _ _ _ _ = _ at h4
    rw [P160.bridge_eq] at h4
    split_ifs at h4
    obtain ⟨d, -, h4⟩ := Option.bind_eq_some_iff.1 h4
    obtain ⟨a, h6, h4⟩ := Option.bind_eq_some_iff.1 h4
    split_ifs at h4
    have h4 := Option.some.inj h4
    refine key s ?_
    dsimp only at h4 ⊢
    rw [← h4]
    have e1 : (y.frame.replace s ((y.frame.sideList s).take ((y.frame.sideList s).length - j - 2)) a).active = a := by cases s <;> rfl
    have e2 : (y.frame.replace s ((y.frame.sideList s).take ((y.frame.sideList s).length - j - 2)) a).sideList s =
      (y.frame.sideList s).take ((y.frame.sideList s).length - j - 2) := by cases s <;> rfl
    rw [e1, e2, ← h6, List.length_take]
    congr 1; omega
  | face s deg xs co =>
    change faceSlots _ _ _ _ _ = _ at h4
    rw [P160.face_eq] at h4
    split_ifs at h4
    · obtain ⟨a, h6, h4⟩ := Option.bind_eq_some_iff.1 h4
      split_ifs at h4
      have h4 := Option.some.inj h4
      refine key s ?_
      dsimp only at h4 ⊢
      rw [← h4]
      have e1 : (y.frame.replace s (y.frame.sideList s).dropLast a).active = a := by cases s <;> rfl
      have e2 : (y.frame.replace s (y.frame.sideList s).dropLast a).sideList s = (y.frame.sideList s).dropLast := by cases s <;> rfl
      rw [e1, e2, ← h6, List.length_dropLast, List.getLast?_eq_getElem?]
    · exfalso
      obtain ⟨a, h6, h4⟩ := Option.bind_eq_some_iff.1 h4
      have h4 := Option.some.inj h4
      cases st with
      | bridge => exact h5.elim
      | face s' runs =>
        have h7 := (h5.2.2.2.1 a (List.mem_of_getLast? h6)).2
        have e1 : W.frame.active = a := by rw [← h4]; cases s <;> rfl
        dsimp only at ha
        rw [e1] at ha
        obtain ⟨i, -, d, -, hd⟩ := (P656.boundary_mem _).1 (h5.2.2.2.1 a (List.mem_of_getLast? h6)).1
        obtain ⟨f, -, hf⟩ := (P659.event_sub hv).2
        dsimp only at f hf
        rw [hf] at hd
        exact h7 (P1312.mem_boundary.2 ⟨f d, hyo (f d) (by rw [hd]; exact ha), hd⟩)

end caller
end CriticalFK.P1649
