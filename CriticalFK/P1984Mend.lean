import CriticalFK.P1921Rings

/-! P1984: a ring is written anew slice by slice. Partial sums at the ends of the slices do not change. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1984
open P1598 (cut cut_length cut_getD)

variable {ι : Type*} {J : Finset ι} {lo hi : ι → ℕ} {V : ι → List ℕ} {r r' : List ℕ}

/-- The list r with the slices of J replaced by the lists V. -/
def mend (J : Finset ι) (lo hi : ι → ℕ) (V : ι → List ℕ) (r : List ℕ) : List ℕ :=
  (List.range r.length).map fun o => if h : ∃ j, j ∈ J ∧ lo j ≤ o ∧ o < hi j then (V h.choose).getD (o - lo h.choose) 0 else r.getD o 0

theorem mend_length : (mend J lo hi V r).length = r.length := by simp [mend]

theorem mend_empty (h : ∀ j, j ∉ J) : mend J lo hi V r = r := by
  have h1 : mend J lo hi V r = (List.range r.length).map fun o => r.getD o 0 :=
    List.map_congr_left fun o _ => dite_eq_right fun ⟨j, hj, _⟩ => h j hj
  rw [h1]
  refine List.ext_getElem (by simp) fun o _ h2 => ?_
  rw [List.getElem_map, List.getElem_range]
  simp [List.getD_eq_getElem?_getD, h2]

theorem mend_cut (hsep : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → hi i ≤ lo j ∨ hi j ≤ lo i) {j : ι} (hj : j ∈ J) (hle : hi j ≤ r.length)
    (hV : (V j).length = hi j - lo j) : cut (mend J lo hi V r) (lo j) (hi j) = V j := by
  refine List.ext_getElem (by rw [cut_length (by rw [mend_length]; exact hle), hV]) fun k h1 h2 => ?_
  have h3 : lo j + k < hi j := by omega
  have h4 := cut_getD (r := mend J lo hi V r) (a := lo j) (b := hi j) (n := lo j + k) (by omega) h3
  rw [Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some] at h4
  rw [h4]
  have hex : ∃ i, i ∈ J ∧ lo i ≤ lo j + k ∧ lo j + k < hi i := ⟨j, hj, by omega, h3⟩
  have h5 : hex.choose = j := by
    by_contra h
    obtain ⟨g1, g2, g3⟩ := hex.choose_spec
    have := hsep _ g1 _ hj h
    omega
  unfold mend
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega), Option.map_some, Option.getD_some, dite_eq_left hex, h5,
    Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]

theorem take_cut {a b : ℕ} (h : a ≤ b) : (r.take b).sum = (r.take a).sum + (cut r a b).sum := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  unfold cut
  rw [Nat.add_sub_cancel_left, List.take_add, List.sum_append]

/-- Two lists of one length whose slices have the same sums: same partial sums at every place which cuts no slice. -/
theorem sums_eq (hsep : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → hi i ≤ lo j ∨ hi j ≤ lo i) (hcov : ∀ n < r.length, ∃ i ∈ J, lo i ≤ n ∧ n < hi i)
    (hs : ∀ j ∈ J, (cut r' (lo j) (hi j)).sum = (cut r (lo j) (hi j)).sum) :
    ∀ v ≤ r.length, (∀ j ∈ J, ¬ (lo j < v ∧ v < hi j)) → (r'.take v).sum = (r.take v).sum := by
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    intro hv hb
    rcases Nat.eq_zero_or_pos v with rfl | h0
    · simp
    obtain ⟨j, hj, h1, h2⟩ := hcov (v - 1) (by omega)
    have h3 := hb j hj
    have h4 : hi j = v := by omega
    subst h4
    rw [take_cut (r := r') (show lo j ≤ hi j by omega), take_cut (r := r) (show lo j ≤ hi j by omega), hs j hj, ih (lo j) (by omega) (by omega)]
    intro i hi' h
    by_cases hij : i = j
    · subst hij; omega
    · have := hsep i hi' j hj hij; omega

/-- The ends of the slices cut no slice. -/
theorem ends_ok (hab : ∀ j ∈ J, lo j ≤ hi j) (hsep : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → hi i ≤ lo j ∨ hi j ≤ lo i) {j : ι} (hj : j ∈ J) :
    (∀ i ∈ J, ¬ (lo i < lo j ∧ lo j < hi i)) ∧ ∀ i ∈ J, ¬ (lo i < hi j ∧ hi j < hi i) := by
  constructor <;> intro i hi' h <;> have h0 := hab j hj <;> by_cases hij : i = j
  · subst hij; omega
  · have := hsep i hi' j hj hij; omega
  · subst hij; omega
  · have := hsep i hi' j hj hij; omega

/-- **The mended ring**: same length, same sum, new slices, same partial sums at the ends of the slices. -/
theorem mend_spec (hab : ∀ j ∈ J, lo j ≤ hi j) (hle : ∀ j ∈ J, hi j ≤ r.length) (hsep : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → hi i ≤ lo j ∨ hi j ≤ lo i)
    (hcov : ∀ n < r.length, ∃ i ∈ J, lo i ≤ n ∧ n < hi i) (hV : ∀ j ∈ J, (V j).length = hi j - lo j ∧ (V j).sum = (cut r (lo j) (hi j)).sum) :
    (mend J lo hi V r).sum = r.sum ∧ ∀ j ∈ J, cut (mend J lo hi V r) (lo j) (hi j) = V j ∧
      ((mend J lo hi V r).take (lo j)).sum = (r.take (lo j)).sum ∧ ((mend J lo hi V r).take (hi j)).sum = (r.take (hi j)).sum := by
  have h1 : ∀ j ∈ J, cut (mend J lo hi V r) (lo j) (hi j) = V j := fun j hj => mend_cut hsep hj (hle j hj) (hV j hj).1
  have h2 := sums_eq (r' := mend J lo hi V r) hsep hcov fun j hj => by rw [h1 j hj, (hV j hj).2]
  refine ⟨?_, fun j hj => ⟨h1 j hj, h2 _ ((hab j hj).trans (hle j hj)) (ends_ok hab hsep hj).1, h2 _ (hle j hj) (ends_ok hab hsep hj).2⟩⟩
  have h3 := h2 r.length le_rfl fun j hj h => by have := hle j hj; omega
  rwa [List.take_of_length_le (by rw [mend_length]), List.take_length] at h3

end CriticalFK.P1984
