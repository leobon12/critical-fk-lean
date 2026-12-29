import CriticalFK.P1192Side
import CriticalFK.P1192Root
import CriticalFK.P957
import CriticalFK.P964Pool
import CriticalFK.P1879

/-! P2123: the list of old slots on the child of a bridge. The boundary of the child is one interval of the boundary of the
disk before the jump, counted from the active slot; it cuts the interval of the old slots in one interval. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2123
open I01 S08 F14 P1192

/-- The slots of L in E are, apart from the first one, one interval in the order of the old rim. -/
structure Strip (L rim : List ℕ) (E : Set ℕ) (lo n st : ℕ) : Prop where
  rim_le : lo + n ≤ rim.length
  len_le : st + n ≤ L.length
  mem : ∀ i a, 0 < i → L[i]? = some a → (a ∈ E ↔ st ≤ i ∧ i < st + n)
  idx : ∀ i a, i < n → L[st + i]? = some a → rim.idxOf a = lo + i

/-- C is the interval of L with j entries from the place o on. -/
structure Part (L C : List ℕ) (o j : ℕ) : Prop where
  pos : 0 < o
  le : o + j ≤ L.length
  len : C.length = j
  get : ∀ i < j, C[i]? = L[o + i]?

variable {L C rim : List ℕ} {E : Set ℕ} {lo n st o j : ℕ}

theorem Part.mem (h : Part L C o j) (hL : L.Nodup) {i a : ℕ} (hi : L[i]? = some a) : a ∈ C ↔ o ≤ i ∧ i < o + j := by
  constructor
  · intro ha
    obtain ⟨i', hi'⟩ := List.mem_iff_getElem?.1 ha
    have h1 : i' < j := h.len ▸ (List.getElem?_eq_some_iff.1 hi').1
    rw [h.get i' h1] at hi'
    obtain ⟨p1, q1⟩ := List.getElem?_eq_some_iff.1 hi
    obtain ⟨p2, q2⟩ := List.getElem?_eq_some_iff.1 hi'
    have := hL.getElem_inj_iff.1 (q1.trans q2.symm)
    omega
  · rintro ⟨h1, h2⟩
    refine List.mem_of_getElem? (i := i - o) ?_
    rw [h.get _ (by omega), show o + (i - o) = i by omega]
    exact hi

theorem strip_kid (S : Strip L rim E lo n st) (h : Part L C o j) (hne : ∃ a ∈ C, a ∈ E) :
    max st o < min (st + n) (o + j) ∧
      Strip C rim (E ∩ {a | a ∈ C}) (lo + (max st o - st)) (min (st + n) (o + j) - max st o) (max st o - o) := by
  have h0 := h.pos
  have hmain : max st o < min (st + n) (o + j) := by
    obtain ⟨a, h1, h2⟩ := hne
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 h1
    have hij : i < j := h.len ▸ (List.getElem?_eq_some_iff.1 hi).1
    rw [h.get i hij] at hi
    have := (S.mem _ a (by omega) hi).1 h2
    omega
  have h1 := S.rim_le
  have h2 := S.len_le
  refine ⟨hmain, by omega, by rw [h.len]; omega, fun i a _ ha => ?_, fun i a hi ha => ?_⟩
  · have hij : i < j := h.len ▸ (List.getElem?_eq_some_iff.1 ha).1
    have hC : a ∈ C := List.mem_of_getElem? ha
    rw [h.get i hij] at ha
    have := S.mem _ a (by omega) ha
    simp only [mem_inter_iff, mem_ofPred_eq, hC, and_true, this]
    omega
  · rw [h.get _ (by omega), show o + (max st o - o + i) = st + (max st o - st + i) by omega] at ha
    rw [S.idx _ a (by omega) ha]; omega

/-- Two neighbours on the old rim, at the places q and q+1, of which exactly one lies on C. -/
def Cut (rim C : List ℕ) (q : ℕ) : Prop :=
  ∃ u v, u ∈ rim ∧ v ∈ rim ∧ rim.idxOf u + 1 = q ∧ rim.idxOf v = q ∧ ¬ (u ∈ C ↔ v ∈ C)

theorem cut_at (S : Strip L rim E lo n st) (h : Part L C o j) (hL : L.Nodup) {i : ℕ} (h1 : st < i) (h2 : i < st + n)
    (hi : ¬ ((o ≤ i - 1 ∧ i - 1 < o + j) ↔ (o ≤ i ∧ i < o + j))) : Cut rim C (lo + (i - st)) := by
  have a1 := S.rim_le
  have a2 := S.len_le
  obtain ⟨u, hu⟩ : ∃ u, L[i - 1]? = some u := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨v, hv⟩ : ∃ v, L[i]? = some v := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have k1 := S.idx (i - 1 - st) u (by omega) (by rw [show st + (i - 1 - st) = i - 1 by omega]; exact hu)
  have k2 := S.idx (i - st) v (by omega) (by rw [show st + (i - st) = i by omega]; exact hv)
  refine ⟨u, v, List.idxOf_lt_length_iff.1 (by omega), List.idxOf_lt_length_iff.1 (by omega), by omega, k2, ?_⟩
  rwa [h.mem hL hu, h.mem hL hv]

/-! ### The two sides of a bridge -/

/-- Place of the child: next to the active slot on the left, at the end of the boundary on the right. -/
def offset (s : Side) (len j : ℕ) : ℕ := if s = .left then 1 else len - j

theorem pointed_frame {k : ℕ+} {M : ST1.Decorated k} {z : PeelState M} (hz : z.Valid) : pointed z = P656.frameRim z.frame := by
  obtain ⟨i, hi⟩ := P656.valid_frameRim hz
  have hnd := P656.boundary_nodup z.disk hz.1
  have hmem : z.frame.active ∈ z.disk.boundary := by
    rw [← List.mem_rotate (n := i), hi]; simp [P656.frameRim]
  have hlt := List.idxOf_lt_length_of_mem hmem
  rw [← hi]
  refine P656.rotate_eq_of_first hnd (by omega) ?_
  rw [hi, List.getElem?_rotate (by omega), Nat.zero_add, Nat.mod_eq_of_lt hlt, List.getElem?_idxOf hmem]
  rfl

theorem kid_part {k : ℕ} {x : FiniteSample k} {z : PeelState (ST1.representative x.1.1)} {e : PeelEvent (ST1.representative x.1.1)}
    (h : IsPeelEvent x z e) {s : Side} {j : ℕ} (hs : e.step = .bridge s j) :
    Part (pointed z) e.child.boundary (offset s (pointed z).length j) j := by
  have hch := CriticalFK.P799.bridgeBoundaries_of k x z e h s j hs
  have hz := h.1
  have hj : j + 2 ≤ (z.frame.sideList s).length := by
    obtain ⟨-, -, hap, -, hst⟩ := h
    rw [hs] at hst
    cases hi : e.instruction with
    | face _ _ _ _ => rw [hi] at hst; exact hst.elim
    | bridge s' j' w =>
      rw [hi] at hst hap
      obtain ⟨rfl, rfl, -⟩ := hst
      obtain ⟨a, h1, -⟩ := bridgeSlots_data hap
      exact h1
  have hlen : e.child.boundary.length = j := by rw [hch]; exact P799.bridgeList_length _ _ (by omega)
  rw [pointed_frame hz]
  have hL : (P656.frameRim z.frame).length = z.frame.left.length + z.frame.right.length + 2 := by simp [P656.frameRim]; omega
  cases s with
  | left =>
    simp only [SlotFrame.sideList] at hj
    refine ⟨by simp [offset], by simp only [offset, ite_true]; omega, hlen, fun i hi => ?_⟩
    rw [hch]
    simp only [offset, ite_true, P799.bridgeList, SlotFrame.sideList, P656.frameRim]
    rw [Nat.add_comm 1 i, List.getElem?_cons_succ, List.getElem?_append_left (by simp; omega), List.getElem?_reverse (by simp; omega),
      List.getElem?_reverse (by omega), List.getElem?_drop, List.length_drop]
    congr 1; omega
  | right =>
    simp only [SlotFrame.sideList] at hj
    have e0 : offset .right (P656.frameRim z.frame).length j = (P656.frameRim z.frame).length - j := by simp [offset]
    rw [e0]
    refine ⟨by omega, by omega, hlen, fun i hi => ?_⟩
    rw [hch, hL]
    simp only [P799.bridgeList, SlotFrame.sideList, P656.frameRim]
    rw [show z.frame.left.length + z.frame.right.length + 2 - j + i = (z.frame.left.length + (z.frame.right.length - j + i) + 1) + 1 by omega,
      List.getElem?_cons_succ, List.getElem?_append_right (by simp; omega), List.length_reverse,
      show z.frame.left.length + (z.frame.right.length - j + i) + 1 - z.frame.left.length = (z.frame.right.length - j + i) + 1 by omega,
      List.getElem?_cons_succ, List.getElem?_drop]

theorem pointed_nodup {k : ℕ+} {M : ST1.Decorated k} {z : PeelState M} (hz : z.Valid) : (pointed z).Nodup :=
  List.nodup_rotate.2 (P656.boundary_nodup z.disk hz.1)

end CriticalFK.P2123
#print axioms CriticalFK.P2123.kid_part
#print axioms CriticalFK.P2123.cut_at
#print axioms CriticalFK.P2123.strip_kid
