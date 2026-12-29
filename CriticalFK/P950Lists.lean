import CriticalFK.P799Plan

/-! P950: boundary slices and the frame rooted at slot zero. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P950
open I01 S03 S08 S48 P490 P656 P657 P799

theorem slice_mem_getElem {xs : List ℕ} (hx : xs.Nodup)
    (lo hi i : ℕ) (hi' : i < xs.length) :
    xs[i] ∈ (xs.take hi).drop lo ↔ lo ≤ i ∧ i < hi := by
  constructor
  · intro hm
    obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hm
    have hj' : lo + j < xs.length := by
      simp only [List.length_drop, List.length_take] at hj
      omega
    simp only [List.getElem_drop, List.getElem_take] at he
    have he' : lo + j = i := hx.getElem_inj_iff.mp he
    simp only [List.length_drop, List.length_take] at hj
    omega
  · rintro ⟨hlo, hhi⟩
    apply List.mem_iff_getElem.mpr
    refine ⟨i - lo, ?_, ?_⟩
    · simp only [List.length_drop, List.length_take]
      omega
    · simp only [List.getElem_drop, List.getElem_take]
      congr 1
      omega

theorem frameAt_zero (xs : List ℕ) {t : ℕ} (ht0 : 0 < t)
    (ht : t < xs.length) :
    frameAt xs 0 t =
      ⟨xs[t], xs[0], ((xs.take t).drop 1).reverse, xs.drop (t+1)⟩ := by
  cases xs with
  | nil => simp at ht
  | cons a xs =>
    cases t with
    | zero => omega
    | succ t =>
      have ht' : t < xs.length := by simpa using ht
      let b : SlotFrame := ⟨xs[t], a, (xs.take t).reverse, xs.drop (t+1)⟩
      have hr : frameRim b = a :: xs := by
        dsimp [frameRim, b]
        rw [List.reverse_reverse]
        congr 1
        simpa using split_list xs ht'
      have hl : b.left.length + 1 = t+1 := by
        simp [b, List.length_take, Nat.min_eq_left (by omega : t ≤ xs.length)]
      have hh := frameAt_frameRim b
      rw [hr, hl] at hh
      simpa [b] using hh

theorem window_prefix_at_index {xs : List ℕ} (hx : xs.Nodup)
    (lo hi t : ℕ) (ht0 : 0 < t) (ht : t < xs.length)
    (hlo : lo ≤ t) (hhi : t < hi) :
    SidePrefix ((xs.take hi).drop lo) (frameAt xs 0 t)
      (initialCounts (some (lo, hi)) (frameAt xs 0 t).lengths) := by
  rw [frameAt_zero xs ht0 ht]
  have htake : min t xs.length = t := Nat.min_eq_left (by omega)
  have hleft : (((xs.take t).drop 1).reverse).length = t-1 := by
    simp only [List.length_reverse, List.length_drop, List.length_take, htake]
  intro s
  cases s with
  | left =>
    change Prefix ((xs.take hi).drop lo) (((xs.take t).drop 1).reverse)
      ((((xs.take t).drop 1).reverse).length + 1 - max lo 1)
    refine ⟨?_, ?_⟩
    · rw [hleft]
      omega
    · intro i hi'
      have hi'' : i < t-1 := by rwa [hleft] at hi'
      simp only [List.getElem_reverse, List.getElem_drop, List.getElem_take,
        List.length_drop, List.length_take, htake, hleft]
      rw [slice_mem_getElem hx]
      omega
  | right =>
    change Prefix ((xs.take hi).drop lo) (xs.drop (t+1))
      (min (xs.drop (t+1)).length
        (hi - ((((xs.take t).drop 1).reverse).length + 2)))
    refine ⟨Nat.min_le_left _ _, ?_⟩
    intro i hi'
    simp only [List.length_drop] at hi'
    simp only [List.getElem_drop, hleft, List.length_drop]
    rw [slice_mem_getElem hx]
    omega

theorem window_prefix (xs : List ℕ) (hx : xs.Nodup) (lo hi t : ℕ)
    (hm : t ∈ (xs.take hi).drop lo) (hne : t ≠ xs[0]?.getD 0) :
    SidePrefix ((xs.take hi).drop lo) (frameAt xs 0 (xs.idxOf t))
      (initialCounts (some (lo, hi)) (frameAt xs 0 (xs.idxOf t)).lengths) := by
  have hmem : t ∈ xs := List.mem_of_mem_take (List.mem_of_mem_drop hm)
  have ht : xs.idxOf t < xs.length := List.idxOf_lt_length_iff.mpr hmem
  have he : xs[xs.idxOf t] = t := by
    have hh := List.getElem?_idxOf hmem
    rwa [List.getElem?_eq_getElem ht, Option.some.injEq] at hh
  have ht0 : 0 < xs.idxOf t := by
    by_contra hn
    have hz : xs.idxOf t = 0 := by omega
    apply hne
    rw [← hz, List.getElem?_idxOf hmem, Option.getD_some]
  have hw := (slice_mem_getElem hx lo hi (xs.idxOf t) ht).mp (by rwa [he])
  exact window_prefix_at_index hx lo hi (xs.idxOf t) ht0 ht hw.1 hw.2

end CriticalFK.P950
