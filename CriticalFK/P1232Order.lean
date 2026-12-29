import CriticalFK.P909Data
import CriticalFK.P910Good
import CriticalFK.P910Walk

/-! P1232: the caller at the address `[i]` is the detached disk number `pick q i`, as soon as the last survivor is smaller. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P1232
open I01 S48 P658 P909 P910 List List.MergeSort.Internal

/-- One additional small entry behind the list does not move the larger ones (converse of `P910.sort_append`). -/
theorem sort_append_mpr {α : Type*} (key : α → ℕ) (l : List α) (t : Option α) {r i : ℕ} {c : α} (ht : ∀ d ∈ t, key d ≤ r) (hr : r < key c)
    (h : (l.mergeSort (down key))[i]? = some c) : ((l ++ t.toList).mergeSort (down key))[i]? = some c := by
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
    change (l.mergeSort le)[i]? = some c at h
    rw [hB] at h
    change ((l ++ [t]).mergeSort le)[i]? = some c
    rw [hA]
    by_cases hi : i < (s1.map Prod.fst).length
    · rw [getElem?_append_left hi] at h ⊢
      exact h
    · rw [getElem?_append_right (by omega)] at h
      have := (pairwise_cons.1 (pairwise_append.1 hsorted).2.1).1 c (mem_of_getElem? h)
      omega

variable {k : ℕ} {x : FiniteSample k}

theorem size_cut (c : FanCaller (ST1.representative x.1.1)) (ht : (c.target x).isSome) :
    sizeAt (callerSplit x c, callerSteps x c) = fun j => (cut x c).getD j 0 := by
  obtain ⟨r, hr⟩ := caller_perimeters c ht
  funext j
  unfold sizeAt
  dsimp only
  have hl : (cut x c).length = (callerSteps x c).length := by simp [cut, steps_length]
  split_ifs with h
  · rw [hr]
    change ((cut x c ++ [r])[j]?).getD 0 = _
    rw [getElem?_append_left (by omega), List.getD_eq_getElem?_getD]
  · rw [List.getD_eq_getElem?_getD, getElem?_eq_none (by omega)]; rfl

theorem pick_cut (c : FanCaller (ST1.representative x.1.1)) (ht : (c.target x).isSome) (i : ℕ) :
    pick (callerSplit x c, callerSteps x c) i = sel (cut x c) i := by
  unfold pick sel
  rw [size_cut c ht]
  have hl : (cut x c).length = (callerSteps x c).length := by simp [cut, steps_length]
  rw [hl]

/-- The child of rank `i`. -/
theorem child_at {c : FanCaller (ST1.representative x.1.1)} (ht : (c.target x).isSome) {i : ℕ}
    (hp : 0 < pick (callerSplit x c, callerSteps x c) i)
    (hr : rest (callerSplit x c) (callerSteps x c) < sizeAt (callerSplit x c, callerSteps x c) (pick (callerSplit x c, callerSteps x c) i)) :
    ∃ ev, (callerTrace x c)[pick (callerSplit x c, callerSteps x c) i]? = some ev ∧
      ev.child.filling.1 = sizeAt (callerSplit x c, callerSteps x c) (pick (callerSplit x c, callerSteps x c) i) ∧
      (callerChildren x c)[i]? = some (detachedCaller x c ev) := by
  have hl : (cut x c).length = (callerTrace x c).length := by simp [cut]
  have hi : i < (callerTrace x c).length := by
    by_contra h
    rw [pick_cut c ht] at hp
    unfold sel at hp
    rw [getElem?_eq_none (by rw [length_mergeSort, length_range, hl]; omega)] at hp
    exact lt_irrefl _ hp
  have hne : callerTrace x c ≠ [] := by intro h; rw [h] at hi; simp at hi
  have hil : i < (((callerTrace x c).map (detachedCaller x c)).mergeSort (down per)).length := by rw [length_mergeSort, length_map]; exact hi
  obtain ⟨d, h1⟩ : ∃ d, (((callerTrace x c).map (detachedCaller x c)).mergeSort (down per))[i]? = some d := ⟨_, getElem?_eq_getElem hil⟩
  have h2 := sort_sel per _ h1
  rw [detached_cut, ← pick_cut c ht, getElem?_map, Option.map_eq_some_iff] at h2
  obtain ⟨ev, he, hd⟩ := h2
  have hs : ev.child.filling.1 = sizeAt (callerSplit x c, callerSteps x c) (pick (callerSplit x c, callerSteps x c) i) := by
    rw [size_cut c ht]
    simp only [List.getD_eq_getElem?_getD, cut, getElem?_map, he, Option.map_some, Option.getD_some]
  refine ⟨ev, he, hs, ?_⟩
  rw [children_eq, hd]
  refine sort_append_mpr per _ (terminalCaller x c) (fun e h => (terminal_perimeter h hne).ge) ?_ h1
  rw [← hd, per, detached_disk, hs]
  exact hr

end CriticalFK.P1232
#print axioms CriticalFK.P1232.child_at
