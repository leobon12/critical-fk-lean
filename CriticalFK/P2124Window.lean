import CriticalFK.P1230Slots
import CriticalFK.P1232Slots
import CriticalFK.P1879Rim
import CriticalFK.P1192Side

/-! P2124: which old slots a bridge disk of a sweep keeps, counted from the state at the start of the sweep, and where they lie
on the boundary of the disk. No limit. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2124
open I01 S03 S08 S48 P656 P799 P1230

variable {k : ℕ} {x : FiniteSample k}

/-- **Old slots of a bridge disk.** The state z is the start; the first n slots of its sides are old. -/
theorem child_window {E : List ℕ} {fuel : ℕ} {z : PeelState (ST1.representative x.1.1)} {n : SideLengths}
    (ho : OldBoundary E z.disk) (hn : SidePrefix E z.frame n) {i : ℕ} {e} (he : (peelTrace x fuel z)[i]? = some e)
    {s : F14.Side} {j : ℕ} (hs : e.step = .bridge s j) :
    ∃ b, runLengths z.frame.lengths (((peelTrace x fuel z).map (·.step)).take i) = some b ∧ j + 2 ≤ b.get s ∧ e.child.filling.1 = j ∧
      (kept z.frame.lengths n ((peelTrace x fuel z).map (·.step)) i).get s ≤ b.get s ∧
      (∀ u, u ∈ E ∧ u ∈ e.child.boundary ↔ ∃ m, b.get s - j ≤ m ∧ m < (kept z.frame.lengths n ((peelTrace x fuel z).map (·.step)) i).get s ∧
        (z.frame.sideList s)[m]? = some u) ∧
      ∀ m u, b.get s - j ≤ m → m < (kept z.frame.lengths n ((peelTrace x fuel z).map (·.step)) i).get s →
        (z.frame.sideList s)[m]? = some u → e.child.boundary.idxOf u = match s with | .left => b.get s - 1 - m | .right => m - (b.get s - j) := by
  obtain ⟨y, h1, h2, h3, h4⟩ := trace_state E z.frame.sideList fuel z n ho hn (fun _ _ _ => rfl) i e he
  set K := (kept z.frame.lengths n ((peelTrace x fuel z).map (·.step)) i) with hK
  have hb := bridgeBoundaries_of k x y e h1 s j hs
  have hj : j + 2 ≤ y.frame.lengths.get s := by
    have := h1.2.2.2.1
    rw [hs] at this
    simp only [lengthStep] at this
    split_ifs at this with h; exact h
  have hKl : K.get s ≤ y.frame.lengths.get s := by rw [lengths_get]; exact (h3 s).1
  have hinj : Function.Injective e.child.dart := by
    obtain ⟨⟨f, hf, hf'⟩, -⟩ := P659.event_sub h1
    exact fun a b hab => hf.inj (h1.1.1 (by rw [← hf' a, ← hf' b]; exact hab))
  have hnd := boundary_nodup e.child hinj
  have hfill : e.child.filling.1 = j := by
    rw [← boundary_length, hb]
    have : j ≤ (y.frame.sideList s).length := by rw [← lengths_get]; omega
    cases s <;> simp only [bridgeList, List.length_reverse, List.length_drop] <;> omega
  refine ⟨_, h2, hj, hfill, hKl, fun u => ?_, fun m u h5 h6 h7 => ?_⟩
  · rw [hb, mem_bridgeList]
    constructor
    · rintro ⟨hu, m, h5, h6⟩
      obtain ⟨q1, q2⟩ := List.getElem?_eq_some_iff.1 h6
      have h7 : m < K.get s := ((h3 s).2 m q1).1 (by rw [q2]; exact hu)
      exact ⟨m, by rw [lengths_get]; exact h5, h7, (h4 s m h7).symm.trans h6⟩
    · rintro ⟨m, h5, h6, h7⟩
      have h8 := (h4 s m h6).trans h7
      obtain ⟨q1, q2⟩ := List.getElem?_eq_some_iff.1 h8
      exact ⟨by rw [← q2]; exact ((h3 s).2 m q1).2 h6, m, by rw [← lengths_get]; exact h5, h8⟩
  · have h8 := (h4 s m h6).trans h7
    rw [lengths_get] at h5 hj ⊢
    have hm := (List.getElem?_eq_some_iff.1 h8).1
    have key : ∀ r, e.child.boundary[r]? = some u → e.child.boundary.idxOf u = r := fun r hr => by
      obtain ⟨hl, he⟩ := List.getElem?_eq_some_iff.1 hr
      rw [← he]; exact hnd.idxOf_getElem _ _
    cases s with
    | left =>
      refine key _ ?_
      simp only [SlotFrame.sideList] at h5 hj hm h8 ⊢
      rw [hb]
      simp only [bridgeList, SlotFrame.sideList]
      rw [List.getElem?_reverse (by rw [List.length_drop]; omega), List.getElem?_drop, List.length_drop, ← h8]
      congr 1; omega
    | right =>
      refine key _ ?_
      simp only [SlotFrame.sideList] at h5 hj hm h8 ⊢
      rw [hb]
      simp only [bridgeList, SlotFrame.sideList]
      rw [List.getElem?_drop, ← h8]
      congr 1; omega

/-- The boundary, read from the active slot, is the rim of the frame. -/
theorem pointed_rim {z : PeelState (ST1.representative x.1.1)} (hz : z.Valid) : P1192.pointed z = frameRim z.frame := by
  obtain ⟨i, hi⟩ := valid_frameRim hz
  have hn := boundary_nodup z.disk hz.1
  have hp : 0 < z.disk.boundary.length := by
    have := congrArg List.length hi
    rw [List.length_rotate, frameRim_length] at this
    rw [this]; simp [SideLengths.perimeter]
  have h0 : (z.disk.boundary.rotate i)[0]? = some z.frame.active := by rw [hi]; rfl
  have hm : z.frame.active ∈ z.disk.boundary := List.mem_rotate.1 (List.mem_of_getElem? h0)
  rw [List.getElem?_rotate hp, Nat.zero_add] at h0
  obtain ⟨q1, q2⟩ := List.getElem?_eq_some_iff.1 h0
  unfold P1192.pointed
  rw [← hi, ← List.rotate_mod _ i]
  congr 1
  rw [← q2]
  exact hn.idxOf_getElem _ _

/-- An arc of old slots around the target gives prefixes on both sides. -/
theorem prefix_of_arc {f : SlotFrame} {E : List ℕ} {st n : ℕ}
    (h : ∀ i a, 0 < i → (frameRim f)[i]? = some a → (a ∈ E ↔ st ≤ i ∧ i < st + n)) (ht : f.target ∈ E) :
    st ≤ f.left.length + 1 ∧ f.left.length + 1 < st + n ∧
      SidePrefix E f ⟨f.left.length + 1 - max st 1, min f.right.length (st + n - (f.left.length + 2))⟩ := by
  have h0 := (h _ _ (Nat.succ_pos _) (frameRim_target f)).1 ht
  refine ⟨h0.1, h0.2, fun s => ?_⟩
  cases s with
  | left =>
    refine ⟨by simp only [SlotFrame.sideList, SideLengths.get]; omega, fun i hi => ?_⟩
    simp only [SlotFrame.sideList] at hi
    have h1 := h _ _ (by omega) (P1232.rim_left f (List.getElem?_eq_getElem hi))
    simp only [SlotFrame.sideList, SideLengths.get]
    rw [h1]; omega
  | right =>
    refine ⟨by simp only [SlotFrame.sideList, SideLengths.get]; omega, fun i hi => ?_⟩
    simp only [SlotFrame.sideList] at hi
    have h1 := h _ _ (by omega) (P1232.rim_right f (List.getElem?_eq_getElem hi))
    simp only [SlotFrame.sideList, SideLengths.get]
    rw [h1]; omega

end CriticalFK.P2124
