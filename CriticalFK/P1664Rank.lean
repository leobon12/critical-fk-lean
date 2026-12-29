import CriticalFK.P1664Rules
import CriticalFK.P967Swap
import CriticalFK.P1291Block

/-! P1664: the rank of an attached disk inside of its own sweep is at most its number in the block. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1664
open I01 S48 P967

section list
variable {α : Type*}

theorem pair_places {l : List α} {a b : α} (h : [a,b].Sublist l) :
    ∃ i j : ℕ, i < j ∧ l[i]? = some a ∧ l[j]? = some b := by
  induction l with
  | nil => cases h
  | cons c l ih =>
    cases h with
    | cons _ h =>
      obtain ⟨i, j, h1, h2, h3⟩ := ih h
      exact ⟨i+1, j+1, by omega, h2, h3⟩
    | cons_cons _ h =>
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 (List.singleton_sublist.1 h)
      exact ⟨0, j+1, by omega, rfl, hj⟩

theorem places_pair {l : List α} {a b : α} {i j : ℕ} (hij : i < j) (ha : l[i]? = some a)
    (hb : l[j]? = some b) : [a,b].Sublist l := by
  induction l generalizing i j with
  | nil => simp at ha
  | cons c l ih =>
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero =>
        obtain rfl := Option.some.inj ha
        exact .cons_cons _ (List.singleton_sublist.2 (List.mem_of_getElem? hb))
      | succ i => exact .cons _ (ih (by omega) ha hb)

theorem place_unique {l : List α} (hl : l.Nodup) {i j : ℕ} {a : α} (hi : l[i]? = some a)
    (hj : l[j]? = some a) : i = j := by
  obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 hi
  obtain ⟨h3, h4⟩ := List.getElem?_eq_some_iff.1 hj
  exact (List.Nodup.getElem_inj_iff hl).1 (h2.trans h4.symm)

/-- In the stable order by size, a larger element, or an equal one which came earlier, is earlier. -/
theorem sorted_before (f : α → ℕ) {L : List α} (hL : L.Nodup) {x y : α} {i j : ℕ}
    (hx : (L.mergeSort fun x y => decide (f x ≥ f y))[i]? = some x)
    (hy : (L.mergeSort fun x y => decide (f x ≥ f y))[j]? = some y)
    (h : f y < f x ∨ f x = f y ∧ [x,y].Sublist L) (hne : x ≠ y) : i < j := by
  have T : ∀ a b c : α, decide (f a ≥ f b) = true → decide (f b ≥ f c) = true →
      decide (f a ≥ f c) = true := fun a b c h1 h2 => by
    simp only [decide_eq_true_eq] at h1 h2 ⊢; omega
  have U : ∀ a b : α, (decide (f a ≥ f b) || decide (f b ≥ f a)) = true := fun a b => by
    simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
  have hS : (L.mergeSort fun x y => decide (f x ≥ f y)).Nodup := (List.mergeSort_perm _ _).nodup_iff.2 hL
  rcases h with h | ⟨h, hs⟩
  · by_contra hc
    rcases Nat.eq_or_lt_of_le (not_lt.1 hc) with rfl | hlt
    · exact hne (Option.some.inj (hx.symm.trans hy))
    · obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 hx
      obtain ⟨h3, h4⟩ := List.getElem?_eq_some_iff.1 hy
      have := List.pairwise_iff_getElem.1 (List.pairwise_mergeSort T U L) j i h3 h1 hlt
      rw [h2, h4, decide_eq_true_eq] at this
      omega
  · have h1 := List.pair_sublist_mergeSort (le := fun x y => decide (f x ≥ f y)) T U
      (by simp only [decide_eq_true_eq]; omega) hs
    obtain ⟨i', j', hij, hi, hj⟩ := pair_places h1
    rwa [place_unique hS hx hi, place_unique hS hy hj]
end list

variable {c : FiniteChartCode} {b : Fin c.blocks}

theorem sweepList_nodup (a : BlockAtom c b) : (sweepList a).Nodup := by
  unfold sweepList
  refine List.nodup_flatMap.2 ⟨fun i _ => List.nodup_ofFn.2 fun k k' h => ?_, ?_⟩
  · simp only [Prod.mk.injEq] at h
    exact Fin.ext h.2.2.2
  · refine (List.nodup_finRange _).imp fun {i j} hij d h1 h2 => ?_
    obtain ⟨k, rfl⟩ := List.mem_ofFn.1 h1
    obtain ⟨k', h⟩ := List.mem_ofFn.1 h2
    simp only [Prod.mk.injEq] at h
    exact hij (Fin.ext h.2.2.1.symm)

/-- The entry `k` of sweep `r`. -/
def entryOf (a : BlockAtom c b) (r : Fin (compiledLayout c b).sweeps.length) (k : Fin (a.1.1.1.1 r)) :
    BlockDisk := ((a.1.1.1.2 r k).2.2,(true,r.val,k.val))

theorem entry_mem (a : BlockAtom c b) (r) (k) : entryOf a r k ∈ sweepList a :=
  List.mem_flatMap.2 ⟨r, List.mem_finRange _, List.mem_ofFn.2 ⟨k, rfl⟩⟩

theorem entry_pair (a : BlockAtom c b) (r) {k k'} (h : k < k') :
    [entryOf a r k,entryOf a r k'].Sublist (sweepList a) := by
  have h1 : (List.ofFn (entryOf a r)).Sublist (sweepList a) := by
    obtain ⟨s, t, hst⟩ := List.append_of_mem (List.mem_finRange r)
    unfold sweepList
    rw [hst, List.flatMap_append, List.flatMap_cons]
    exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)
  refine (places_pair (i := k.val) (j := k'.val) h ?_ ?_).trans h1 <;> simp

theorem rank_le (a : BlockAtom c b) {i : ℕ} (hi : i < (blockDisks a).length) {r k}
    (h : blockDiskAt a i = entryOf a r k) :
    (Finset.univ.filter fun k' : Fin (a.1.1.1.1 r) => (entryOf a r k).1.1 < (entryOf a r k').1.1 ∨
      (entryOf a r k').1.1 = (entryOf a r k).1.1 ∧ k' < k).card ≤ i := by
  have h0 : (blockDisks a)[i]? = some (entryOf a r k) := by
    rw [← h]; unfold blockDiskAt
    rw [List.getElem?_eq_getElem hi]; rfl
  rw [blockDisks_split] at h0
  have hT : (terminalList a).length ≤ i := by
    by_contra! hc
    rw [List.getElem?_append_left hc] at h0
    obtain ⟨j, hj⟩ := List.mem_ofFn.1 (List.mem_of_getElem? h0)
    simp [entryOf] at hj
  rw [List.getElem?_append_right hT] at h0
  set S := (sweepList a).mergeSort fun x y => decide (x.1.1 ≥ y.1.1) with hS
  have hmem : ∀ k', ∃ j, S[j]? = some (entryOf a r k') := fun k' =>
    List.mem_iff_getElem?.1 (List.mem_mergeSort.2 (entry_mem a r k'))
  choose g hg using hmem
  refine (Finset.card_le_card_of_injOn g (t := Finset.range (i - (terminalList a).length)) ?_ ?_).trans
    (by rw [Finset.card_range]; omega)
  · intro k' hk'
    have hk := (Finset.mem_filter.1 hk').2
    refine Finset.mem_coe.2 (Finset.mem_range.2
      (sorted_before (fun d : BlockDisk => d.1.1) (sweepList_nodup a) (hg k') h0 ?_ ?_))
    · exact hk.imp id fun h => ⟨h.1, entry_pair a r h.2⟩
    · intro he
      have h1 := congrArg (fun d : BlockDisk => d.2.2.2) he
      have h2 := congrArg (fun d : BlockDisk => d.1.1) he
      dsimp only [entryOf] at h1 hk h2
      omega
  · intro k₁ _ k₂ _ he
    have h1 := hg k₁
    rw [he, hg k₂] at h1
    exact Fin.ext (congrArg (fun d : BlockDisk => d.2.2.2) (Option.some.inj h1)).symm

end CriticalFK.P1664
