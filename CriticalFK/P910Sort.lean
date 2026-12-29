import Mathlib.Data.List.Sort
import Mathlib.Data.Fintype.Basic

/-! P910: stable sorting by decreasing keys: one additional small entry does not move the larger ones, and counting positive keys. -/
noncomputable section
namespace CriticalFK.P910
open List List.MergeSort.Internal

variable {α : Type*}

/-- The comparison used by `I01.callerChildren`. -/
abbrev down (key : α → ℕ) (a b : α) : Bool := decide (key a ≥ key b)

theorem down_trans (key : α → ℕ) (a b c : α) : down key a b → down key b c → down key a c := by
  simp only [down, decide_eq_true_eq]; omega
theorem down_total (key : α → ℕ) (a b : α) : (down key a b || down key b a) = true := by
  simp only [down, Bool.or_eq_true, decide_eq_true_eq]; omega

theorem sorted_down (key : α → ℕ) (l : List α) : (l.mergeSort (down key)).Pairwise fun a b => key b ≤ key a :=
  (pairwise_mergeSort (down_trans key) (down_total key) l).imp fun h => by simpa [down] using h

theorem zip_antisymm (key : α → ℕ) (l : List α) {a b : α × ℕ} (ha : a ∈ l.zipIdx) (hb : b ∈ l.zipIdx)
    (h1 : zipIdxLE (down key) a b = true) (h2 : zipIdxLE (down key) b a = true) : a = b := by
  have h3 : a.2 = b.2 := by
    unfold zipIdxLE at h1 h2
    simp only [down] at h1 h2
    split_ifs at h1 h2 <;> simp_all <;> omega
  have h4 := mem_zipIdx_iff_getElem?.1 ha
  have h5 := mem_zipIdx_iff_getElem?.1 hb
  rw [h3, h5] at h4
  exact Prod.ext (Option.some.inj h4).symm h3

/-- Entries larger than the additional one keep their place. -/
theorem sort_append (key : α → ℕ) (l : List α) (t : Option α) {r i : ℕ} {c : α} (ht : ∀ d ∈ t, key d ≤ r) (hr : r < key c)
    (h : ((l ++ t.toList).mergeSort (down key))[i]? = some c) : (l.mergeSort (down key))[i]? = some c := by
  cases t with
  | none => simpa using h
  | some t =>
    have htr : key t ≤ r := ht t rfl
    let le := down key
    have T := zipIdxLE_trans (down_trans key)
    have U := zipIdxLE_total (down_total key)
    have hz : (l ++ [t]).zipIdx = l.zipIdx ++ [(t, l.length)] := by rw [zipIdx_append]; simp
    have hm : (t, l.length) ∈ ((l ++ [t]).zipIdx).mergeSort (zipIdxLE le) := by rw [mem_mergeSort, hz]; simp
    obtain ⟨s1, s2, hs⟩ := append_of_mem hm
    have hp := pairwise_mergeSort T U ((l ++ [t]).zipIdx)
    rw [hs] at hp
    have hperm : s1 ++ s2 ~ l.zipIdx := by
      have h1 : s1 ++ (t, l.length) :: s2 ~ l.zipIdx ++ [(t, l.length)] := by
        rw [← hs, ← hz]; exact mergeSort_perm _ _
      have h2 : (t, l.length) :: (s1 ++ s2) ~ (t, l.length) :: l.zipIdx :=
        perm_middle.symm.trans (h1.trans (perm_append_singleton _ _))
      exact (perm_cons _).1 h2
    have he : (l.zipIdx).mergeSort (zipIdxLE le) = s1 ++ s2 := by
      refine Perm.eq_of_pairwise (le := fun a b => zipIdxLE le a b = true) (fun a b ha hb => ?_) (pairwise_mergeSort T U _)
        (hp.sublist ((List.Sublist.refl s1).append (sublist_cons_self _ s2))) ((mergeSort_perm _ _).trans hperm.symm)
      exact zip_antisymm key l (mem_mergeSort.1 ha) (hperm.mem_iff.1 hb)
    have hA : (l ++ [t]).mergeSort le = s1.map Prod.fst ++ t :: s2.map Prod.fst := by
      rw [← mergeSort_zipIdx, hs]; simp
    have hB : l.mergeSort le = s1.map Prod.fst ++ s2.map Prod.fst := by
      rw [← mergeSort_zipIdx, he]; simp
    have hsorted := sorted_down key (l ++ [t])
    change ((l ++ [t]).mergeSort le).Pairwise _ at hsorted
    rw [hA] at hsorted
    change ((l ++ [t]).mergeSort le)[i]? = some c at h
    rw [hA] at h
    change (l.mergeSort le)[i]? = some c
    rw [hB]
    by_cases hi : i < (s1.map Prod.fst).length
    · rw [getElem?_append_left hi] at h ⊢
      exact h
    · rw [getElem?_append_right (by omega)] at h
      have hc := mem_of_getElem? h
      have : key c ≤ key t := by
        rcases mem_cons.1 hc with rfl | hc
        · exact le_rfl
        · exact (pairwise_cons.1 (pairwise_append.1 hsorted).2.1).1 c hc
      omega

/-- Number of the entry which is sorted to the place `i`; it depends on the keys only. -/
def sel (P : List ℕ) (i : ℕ) : ℕ := (((List.range P.length).mergeSort (down fun j => P.getD j 0))[i]?).getD 0

theorem sort_sel (key : α → ℕ) (l : List α) {i : ℕ} {c : α} (h : (l.mergeSort (down key))[i]? = some c) :
    l[sel (l.map key) i]? = some c := by
  let f : ℕ → α := fun j => (l[j]?).getD c
  have hl : (List.range l.length).map f = l := by
    apply ext_getElem (by simp)
    intro j h1 h2
    simp [f, h2]
  have hs : ((List.range l.length).mergeSort (down fun j => (l.map key).getD j 0)).map f = l.mergeSort (down key) := by
    conv_rhs => rw [← hl]
    refine map_mergeSort fun a ha b hb => ?_
    have ha' := List.mem_range.1 ha
    have hb' := List.mem_range.1 hb
    simp [down, f, ha', hb']
  rw [← hs, getElem?_map, Option.map_eq_some_iff] at h
  obtain ⟨e, he, hc⟩ := h
  have hlt : e < l.length := List.mem_range.1 (mem_mergeSort.1 (mem_of_getElem? he))
  have hsel : sel (l.map key) i = e := by
    unfold sel
    rw [length_map, he, Option.getD_some]
  rw [hsel, getElem?_eq_getElem hlt, ← hc]
  simp [f, hlt]

/-- The positive keys stand at the first places. -/
theorem count_of_pos (key : α → ℕ) (l : List α) {j : ℕ} {c : α} (h : (l.mergeSort (down key))[j]? = some c) (hc : 0 < key c) :
    j + 1 ≤ l.countP fun a => decide (0 < key a) := by
  have hs := sorted_down key l
  rw [← (mergeSort_perm l (down key)).countP_eq]
  set A := l.mergeSort (down key)
  obtain ⟨hj, he⟩ := List.getElem?_eq_some_iff.1 h
  have h1 : (A.take (j + 1)).countP (fun a => decide (0 < key a)) = j + 1 := by
    have : (A.take (j + 1)).length = j + 1 := by simp; omega
    refine (countP_eq_length.2 ?_).trans this
    intro a ha
    obtain ⟨n, hn, rfl⟩ := getElem_of_mem ha
    rw [getElem_take]
    have hn' : n ≤ j := by rw [length_take] at hn; omega
    rw [decide_eq_true_eq]
    refine hc.trans_le ?_
    rw [← he]
    rcases hn'.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact pairwise_iff_getElem.1 hs n j _ _ hlt
  rw [← h1]
  exact (take_sublist _ _).countP_le

theorem pos_of_count (key : α → ℕ) (l : List α) {j : ℕ} (h : j < l.countP fun a => decide (0 < key a)) :
    ∃ c, (l.mergeSort (down key))[j]? = some c ∧ 0 < key c := by
  have hs := sorted_down key l
  rw [← (mergeSort_perm l (down key)).countP_eq] at h
  set A := l.mergeSort (down key)
  have hj : j < A.length := h.trans_le countP_le_length
  refine ⟨A[j], getElem?_eq_getElem hj, ?_⟩
  by_contra hn
  have h0 : key A[j] = 0 := by omega
  have h1 : (A.drop j).countP (fun a => decide (0 < key a)) = 0 := by
    rw [countP_eq_zero]
    intro a ha
    obtain ⟨n, hn, rfl⟩ := getElem_of_mem ha
    rw [getElem_drop, decide_eq_true_eq]
    rcases Nat.eq_zero_or_pos n with rfl | hp
    · simp [h0]
    · have := pairwise_iff_getElem.1 hs j (j + n) hj (by rw [length_drop] at hn; omega) (by omega)
      omega
  have h2 : A.countP (fun a => decide (0 < key a)) ≤ j := by
    conv_lhs => rw [← take_append_drop j A, countP_append, h1, Nat.add_zero]
    exact countP_le_length.trans (by simp)
  omega

end CriticalFK.P910
