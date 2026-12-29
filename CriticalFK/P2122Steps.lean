import CriticalFK.P965Moves
import CriticalFK.P659FrameUnique
import CriticalFK.P1649Step
import CriticalFK.P1988Slots
import CriticalFK.P1513Follow
import CriticalFK.P1192Defs

/-! P2122: one window of steps of a caller, read on the boundary from the active slot on. The places strictly between
`loss left` and `length - loss right` survive and are moved by `gain left - loss left`; all other places are new. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2122
open I01 S08 P965 P656 P1192 F14

variable {x : PalmSample} {n : S12.Address} {c : FanCaller (ST1.representative x.2.1.1.1)}

/-- Swallowed slots of one side in the steps from l to r. -/
def loss (x : PalmSample) (n : S12.Address) (l r : ℕ) (s : Side) : ℕ := sideLen x n l s - low x n l r s
/-- New slots of one side in the steps from l to r. -/
def gain (x : PalmSample) (n : S12.Address) (l r : ℕ) (s : Side) : ℕ := sideLen x n r s - low x n l r s

theorem pointed_rim {k : ℕ+} {M : ST1.Decorated k} {z : PeelState M} (hz : z.Valid) : pointed z = frameRim z.frame := by
  obtain ⟨i, hi⟩ := valid_frameRim hz
  have hnd := P656.boundary_nodup z.disk hz.1
  have hmem : z.frame.active ∈ z.disk.boundary := by
    rw [← List.mem_rotate (n := i), hi]; simp [frameRim]
  have hlt := List.idxOf_lt_length_of_mem hmem
  rw [← hi]
  refine rotate_eq_of_first hnd (by omega) ?_
  rw [hi, List.getElem?_rotate (by omega), Nat.zero_add, Nat.mod_eq_of_lt hlt, List.getElem?_idxOf hmem]
  rfl

theorem rim_left' (b : SlotFrame) {i : ℕ} (h0 : 0 < i) (h : i ≤ b.left.length) : (frameRim b)[i]? = b.left[b.left.length - i]? := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
  rw [frameRim, List.getElem?_cons_succ, List.getElem?_append_left (by simpa using h), List.getElem?_reverse (by omega)]
  congr 1; omega

theorem rim_target' (b : SlotFrame) : (frameRim b)[b.left.length + 1]? = some b.target := by
  rw [frameRim, List.getElem?_cons_succ, List.getElem?_append_right (by simp)]; simp

theorem rim_right' (b : SlotFrame) (h : ℕ) : (frameRim b)[b.left.length + 2 + h]? = b.right[h]? := by
  rw [show b.left.length + 2 + h = (b.left.length + 1 + h) + 1 by omega, frameRim, List.getElem?_cons_succ,
    List.getElem?_append_right (by simp; omega)]
  simp only [List.length_reverse]
  rw [show b.left.length + 1 + h - b.left.length = h + 1 by omega, List.getElem?_cons_succ]

theorem rim_len (b : SlotFrame) : (frameRim b).length = b.left.length + b.right.length + 2 := by
  simp [frameRim]; omega

theorem low_le (l r : ℕ) (h : l ≤ r) (s : Side) : low x n l r s ≤ sideLen x n l s ∧ low x n l r s ≤ sideLen x n r s :=
  ⟨Nat.sInf_le ⟨l, le_rfl, h, rfl⟩, Nat.sInf_le ⟨r, h, le_rfl, rfl⟩⟩

theorem low_mono {l l' r : ℕ} (h : l' ≤ l) (hr : l ≤ r) (s : Side) : low x n l' r s ≤ low x n l r s := by
  obtain ⟨i, h1, h2, h3⟩ := Nat.sInf_mem (s := {k | ∃ i, l ≤ i ∧ i ≤ r ∧ k = sideLen x n i s}) ⟨_, l, le_rfl, hr, rfl⟩
  exact Nat.sInf_le ⟨i, h.trans h1, h2, h3⟩

theorem side_of {l : ℕ} {z} (hz : mosaicState x n l = some z) (s : Side) : sideLen x n l s = (z.frame.sideList s).length := by
  simp [sideLen, hz]

/-- The state before, the state after, and what the window does. -/
structure Window (x : PalmSample) (c : FanCaller (ST1.representative x.2.1.1.1)) (B B' : List ℕ) (a b u w : ℕ) (T : ℕ) : Prop where
  before : a < T ∧ T + b < B.length
  target : B[T]? = c.target x.2.1
  len : B'.length + a + b = B.length + u + w
  old : ∀ i, a < i → i + b < B.length → B'[i - a + u]? = B[i]?
  new : ∀ i e, 0 < i → (i ≤ u ∨ B'.length ≤ i + w) → B'[i]? = some e → e ∉ c.disk.boundary
  gone : ∀ i e, 0 < i → (i ≤ u ∨ B'.length ≤ i + w) → B'[i]? = some e → e ∉ B

theorem state_zero (hc : mosaicCaller x n = some c) : mosaicState x n 0 = some ⟨c.disk, frameAt c.disk.boundary c.sourceIndex
    (c.disk.boundary.idxOf ((c.target x.2.1).getD c.active))⟩ := by simp [mosaicState, hc]

/-- **One window.** -/
theorem window (hc : mosaicCaller x n = some c) {l r : ℕ} (hlr : l < r) (hr : r ≤ (mosaicTrace x n).length) {z z'}
    (hz : mosaicState x n l = some z) (hz' : mosaicState x n r = some z') :
    Window x c (pointed z) (pointed z') (loss x n l r .left) (loss x n l r .right) (gain x n l r .left) (gain x n l r .right)
      (sideLen x n l .left + 1) := by
  have h0 : 0 < (mosaicTrace x n).length := by omega
  have vz := P1649.valid_state hc h0 hz
  have vz' := P1649.valid_state hc h0 hz'
  have hinj := fun {i : ℕ} {y} (h : mosaicState x n i = some y) => (P1649.valid_state hc h0 h).1
  have pos : ∀ {i : ℕ} {y}, mosaicState x n i = some y → 0 < y.disk.filling.1 := fun {i y} h => by
    obtain ⟨j, hj⟩ := valid_frameRim (P1649.valid_state hc h0 h)
    rw [← P656.boundary_length, ← List.length_rotate (n := j), hj, rim_len]; omega
  have sv : ∀ {i y}, mosaicState x n i = some y → i ≤ r → P799.OldBoundary y.disk.boundary z'.disk ∧
      P799.SidePrefix y.disk.boundary z'.frame (lows x n i r) ∧ P961.Agree y.frame z'.frame (lows x n i r) := fun {i y} h hi => by
    have := survive hc h (pos h) (hinj h) (r - i) (w := z') (by rwa [Nat.add_sub_cancel' hi]) (by omega)
    rwa [Nat.add_sub_cancel' hi] at this
  obtain ⟨-, sq, ag⟩ := sv hz hlr.le
  obtain ⟨-, sp, -⟩ := sv (state_zero hc) (Nat.zero_le r)
  have tg : ∀ {i y}, i ≤ (mosaicTrace x n).length → mosaicState x n i = some y → c.target x.2.1 = some y.frame.target := fun {i y} hi h => by
    have H : P1649.Alive x n := ⟨⟨c, hc⟩, h0⟩
    obtain ⟨t, ht⟩ : ∃ t, c.target x.2.1 = some t := by
      by_contra hn
      push Not at hn
      have : mosaicTrace x n = [] := by simp [mosaicTrace, hc, callerTrace, Option.eq_none_iff_forall_ne_some.2 hn]
      rw [this] at h0; simp at h0
    have h1 := (P1649.isT_iff H (P1649.state_some H (Nat.zero_le _)) (P1649.state_some H hi)).1 (P1988.target_isT H hc ht)
    obtain ⟨y', hy', h2⟩ := h1
    cases h.symm.trans hy'
    rw [ht, h2]
  rw [pointed_rim vz, pointed_rim vz']
  have e1 : ∀ s, sideLen x n l s = (z.frame.sideList s).length := side_of hz
  have e2 : ∀ s, sideLen x n r s = (z'.frame.sideList s).length := side_of hz'
  have L := fun s => low_le (x := x) (n := n) l r hlr.le s
  have eL := e1 .left; have eR := e1 .right; have eL' := e2 .left; have eR' := e2 .right
  have L1 := L .left; have L2 := L .right
  simp only [SlotFrame.sideList] at eL eR eL' eR'
  have A1 := fun h hh => ag .left h (by rw [lows_get]; exact hh)
  have A2 := fun h hh => ag .right h (by rw [lows_get]; exact hh)
  simp only [SlotFrame.sideList] at A1 A2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [rim_len]; unfold loss; omega
  · rw [eL, rim_target', tg (by omega) hz]
  · rw [rim_len, rim_len]; unfold loss gain; omega
  · intro i h1 h2
    rw [rim_len] at h2
    unfold loss at h1 h2 ⊢
    unfold gain
    rcases lt_trichotomy i (z.frame.left.length + 1) with h3 | h3 | h3
    · rw [rim_left' _ (by omega) (by omega), rim_left' _ (by omega) (by omega), ← A1 _ (by omega)]
      congr 1; omega
    · rw [h3, rim_target', show z.frame.left.length + 1 - (sideLen x n l .left - low x n l r .left) + (sideLen x n r .left - low x n l r .left) =
        z'.frame.left.length + 1 by omega, rim_target', ← tg (by omega) hz, tg hr hz']
    · obtain ⟨h, rfl⟩ := Nat.exists_eq_add_of_le (show z.frame.left.length + 2 ≤ i by omega)
      rw [rim_right', ← A2 _ (by omega), ← rim_right']
      congr 1; omega
  · intro i e h1 h2 h3 h4
    have hi := (List.getElem?_eq_some_iff.1 h3).1
    rw [rim_len] at h2 hi
    have m1 := low_mono (x := x) (n := n) (Nat.zero_le l) hlr.le .left
    have m2 := low_mono (x := x) (n := n) (Nat.zero_le l) hlr.le .right
    have old : ∀ s h, (z'.frame.sideList s)[h]? = some e → h < low x n 0 r s := fun s h hh => by
      obtain ⟨q1, q2⟩ := List.getElem?_eq_some_iff.1 hh
      have := ((sp s).2 h q1).1 (by rw [q2]; exact h4)
      rwa [lows_get] at this
    unfold gain at h2
    rcases lt_trichotomy i (z'.frame.left.length + 1) with h5 | h5 | h5
    · rw [rim_left' _ (by omega) (by omega)] at h3
      have := old .left _ h3
      omega
    · omega
    · obtain ⟨h, rfl⟩ := Nat.exists_eq_add_of_le (show z'.frame.left.length + 2 ≤ i by omega)
      rw [rim_right'] at h3
      have := old .right _ h3
      omega
  · intro i e h1 h2 h3 h4
    rw [← pointed_rim vz] at h4
    have h4 : e ∈ z.disk.boundary := List.mem_rotate.1 h4
    have hi := (List.getElem?_eq_some_iff.1 h3).1
    rw [rim_len] at h2 hi
    have m1 := low_mono (x := x) (n := n) (Nat.zero_le l) hlr.le .left
    have m2 := low_mono (x := x) (n := n) (Nat.zero_le l) hlr.le .right
    have old : ∀ s h, (z'.frame.sideList s)[h]? = some e → h < low x n l r s := fun s h hh => by
      obtain ⟨q1, q2⟩ := List.getElem?_eq_some_iff.1 hh
      have := ((sq s).2 h q1).1 (by rw [q2]; exact h4)
      rwa [lows_get] at this
    unfold gain at h2
    rcases lt_trichotomy i (z'.frame.left.length + 1) with h5 | h5 | h5
    · rw [rim_left' _ (by omega) (by omega)] at h3
      have := old .left _ h3
      omega
    · omega
    · obtain ⟨h, rfl⟩ := Nat.exists_eq_add_of_le (show z'.frame.left.length + 2 ≤ i by omega)
      rw [rim_right'] at h3
      have := old .right _ h3
      omega

end CriticalFK.P2122
