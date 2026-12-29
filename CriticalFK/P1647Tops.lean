import CriticalFK.P1647Rim
import CriticalFK.P1644

/-! P1647: when the active slot after a step is an old slot, in terms of the side lengths alone. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1647
open I01 S08 S03 P799 P961 P965 P872

variable {x : PalmSample} {n : S12.Address} {c : FanCaller (ST1.representative x.2.1.1.1)}

variable (hc : mosaicCaller x n = some c) (h0 : 0 < (mosaicTrace x n).length)
include hc h0

/-- **An old active slot** sits below all lengths of its side from the first state up to the last step. -/
theorem top_low {l k : ℕ} (hl : l ≤ k) {z w} (hz : mosaicState x n l = some z)
    (hw : mosaicState x n (k + 1) = some w) {s : F14.Side} (hs : (z.frame.sideList s)[(w.frame.sideList s).length]? = some w.frame.active) :
    (w.frame.sideList s).length < low x n l k s := by
  have h2 := P1374.state_length (by rw [hw]; rfl)
  obtain ⟨y, hy, hv, -, -, h3⟩ := step_data hc (List.getElem?_eq_getElem (show k < (mosaicTrace x n).length by omega))
  cases hw.symm.trans h3
  have hzv := valid_state hc h0 hz
  have ha : (mosaicTrace x n)[k].after.frame.active ∈ z.disk.boundary := (mem_boundary hzv).2 (.inr (.inr ⟨_, _, hs⟩))
  have key : ∀ s', (y.frame.sideList s')[((mosaicTrace x n)[k].after.frame.sideList s').length]? = some (mosaicTrace x n)[k].after.frame.active →
      ((mosaicTrace x n)[k].after.frame.sideList s).length < low x n l k s := by
    intro s' hs'
    have h5 := side_old hc h0 hl hz hy hs'
    have h6 := h5.1.1 ha
    obtain ⟨rfl, -⟩ := side_unique hzv.2.1 (h5.2 h6) hs
    exact h6
  have hyo := old_state hc hl hz hy (oldBoundary_of_subset hzv.1 fun _ h => h)
  clear hs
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

/-- Conversely, a step which takes two or more slots from a side and goes below its earlier lengths ends at an old slot. -/
theorem low_top {l k : ℕ} (hl : l ≤ k) {z y w} (hz : mosaicState x n l = some z) (hy : mosaicState x n k = some y)
    (hw : mosaicState x n (k + 1) = some w) {s : F14.Side} (h1 : (w.frame.sideList s).length < low x n l k s)
    (h2 : (w.frame.sideList s).length + 2 ≤ (y.frame.sideList s).length) :
    (z.frame.sideList s)[(w.frame.sideList s).length]? = some w.frame.active := by
  have h3 : k < (mosaicTrace x n).length := P1374.state_length (by rw [hw]; rfl)
  obtain ⟨y', hy', hv, -, -, h4⟩ := step_data hc (List.getElem?_eq_getElem h3)
  cases hw.symm.trans h4
  cases hy.symm.trans hy'
  refine (side_old hc h0 hl hz hy ?_).2 h1
  generalize (mosaicTrace x n)[k] = e at *
  have h := hv.2.2.1
  have hm := hv.2.2.2.2
  have hL := hv.2.2.2.1
  cases hs : e.step with
  | face s1 runs =>
    exfalso
    rw [hs] at hL
    simp only [lengthStep] at hL
    split_ifs at hL with h5
    have hL := Option.some.inj hL
    simp only [← lengths_get, ← hL] at h2 h5
    cases s <;> cases s1 <;> simp only [SideLengths.set, SideLengths.get] at h2 h5 <;> omega
  | bridge s1 j1 =>
    obtain rfl : s1 = s := by
      by_contra hne
      rw [hs] at hL
      simp only [lengthStep] at hL
      split_ifs at hL with h5
      have hL := Option.some.inj hL
      simp only [← lengths_get, ← hL] at h2
      cases s <;> cases s1 <;> first | exact absurd rfl hne | (simp only [SideLengths.set, SideLengths.get] at h2; omega)
    rw [hs] at hm
    cases hi : e.instruction with
    | face => rw [hi] at hm; exact hm.elim
    | bridge s1 j1 p1 =>
      rw [hi] at hm h
      obtain ⟨rfl, rfl, -⟩ := hm
      change bridgeSlots _ _ _ _ = _ at h
      rw [P160.bridge_eq] at h
      split_ifs at h
      obtain ⟨d, -, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨a, h6, h⟩ := Option.bind_eq_some_iff.1 h
      split_ifs at h
      have h := Option.some.inj h
      rw [← h]
      generalize hN : (y.frame.sideList _).length - _ - 2 = N at *
      have e1 : ∀ s, (y.frame.replace s ((y.frame.sideList s).take N) a).active = a := fun s => by cases s <;> rfl
      have e2 : ∀ s, (y.frame.replace s ((y.frame.sideList s).take N) a).sideList s = (y.frame.sideList s).take N := fun s => by cases s <;> rfl
      rw [e1, e2, ← h6, List.length_take]
      congr 1; omega

end CriticalFK.P1647
