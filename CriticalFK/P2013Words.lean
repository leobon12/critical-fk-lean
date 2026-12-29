import CriticalFK.P1491Plan
import CriticalFK.P1491Use
import CriticalFK.P488Paths
import CriticalFK.P187State

/-! P2013: the side lengths of the polygons of a targeted trace, read from its path; which occurrence begins the slot number `k`. -/
noncomputable section
open Set Filter
open scoped Classical
namespace CriticalFK.P2013
open I01 S03 S08 P1491

/-- Number of slots of the polygon number `u`, less 2 on the two sides. -/
def lft (S : SegmentTrace) (x u : ℕ) : ℤ := (x : ℤ) - 1 + S.path u 0
def rgt (S : SegmentTrace) (x u : ℕ) : ℤ := (S.perimeter : ℤ) - 1 - x + S.path u 1

theorem path_disp (S : SegmentTrace) (a : F14.Side) (u : ℕ) :
    P165.disp (S48.asSequence (wordOf S)) a u = S.path u (if a = .left then 0 else 1) := by
  induction u with
  | zero => simp [P165.disp, SegmentTrace.path]
  | succ u ih =>
    rw [P165.disp_succ, ih]
    unfold SegmentTrace.path sequenceMove S48.asSequence wordOf
    simp only [Int.toNat_natCast, List.getElem?_map]
    rcases h : S.steps[u]? with _ | z
    · have h1 := List.getElem?_eq_none_iff.1 h
      rw [List.take_of_length_le h1, List.take_of_length_le (h1.trans (Nat.le_succ u))]
      simp
    · obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 h
      rw [← List.take_concat_get' _ _ h1, List.map_append, List.sum_append, h2]
      cases a <;> simp

/-- **The lengths of all polygons of a word which can be read to its end.** -/
theorem lens {S : SegmentTrace} {x : ℕ} (h1 : 1 ≤ x) (h2 : x < S.perimeter)
    (h : (runLengths (splitAt S x) (wordOf S)).isSome) {u : ℕ} (hu : u ≤ S.steps.length) :
    ∃ c, beforeLengths (splitAt S x) (S48.asSequence (wordOf S)) u = some c ∧ (c.left : ℤ) = lft S x u ∧ (c.right : ℤ) = rgt S x u := by
  have h3 : P187.Alive (splitAt S x) (S48.asSequence (wordOf S)) S.steps.length := by
    unfold P187.Alive
    rw [P488.before_word _ _ (by simp [wordOf]), List.take_of_length_le (by simp [wordOf])]; exact h
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (P187.alive_mono hu h3)
  have h4 := P187.ht_eq hc .left
  have h5 := P187.ht_eq hc .right
  unfold P187.ht at h4 h5
  rw [path_disp] at h4 h5
  refine ⟨c, hc, ?_, ?_⟩
  · unfold lft; simp only [SideLengths.get, splitAt] at h4; simp at h4; omega
  · unfold rgt; simp only [SideLengths.get, splitAt] at h5; simp at h5; omega

/-- The occurrence at the beginning of slot `k`: slot 0 begins at the tip, read on the right side. -/
def occOf (c : SideLengths) (k : ℕ) : F14.Occurrence :=
  if k = 0 then ⟨.right, c.right⟩ else if k ≤ c.left + 1 then ⟨.left, c.left + 1 - k⟩ else ⟨.right, k - (c.left + 2)⟩

theorem occ_slot {c : SideLengths} {k : ℕ} (hk : k < c.perimeter) :
    S48.occSlot c (occOf c k) = k ∧ (occOf c k).height ≤ c.get (occOf c k).side := by
  have hp : c.perimeter = c.left + c.right + 2 := by unfold SideLengths.perimeter; rfl
  unfold occOf
  split_ifs with h1 h2
  · subst h1
    simp only [S48.occSlot, SideLengths.get, le_refl, and_true]
    rw [show c.left + 2 + c.right = c.perimeter by omega, Nat.mod_self]
  · simp only [S48.occSlot, SideLengths.get]; omega
  · simp only [S48.occSlot, SideLengths.get]
    rw [Nat.mod_eq_of_lt (by omega)]; omega

end CriticalFK.P2013
