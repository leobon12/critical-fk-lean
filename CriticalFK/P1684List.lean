import CriticalFK.P1684Down

/-! P1684: oriented readings of a list (`ori`): number 0 runs with the boundary, number 1 against it. Two near readings of one slot give a
transport row and its count. -/
noncomputable section
open Set
open scoped Classical BigOperators
namespace CriticalFK.P1684
open I01 S03 P872 P873 P875 P1514 P1683
open P865 hiding reqs

/-- The oriented reading of the entry number `i`, a slot `v`, of a list. -/
def ori (k : ℕ) (A : List ℕ) (i v : ℕ) : Crd := if k = 0 then crn A i else (-(i : ℤ), fun w => -(total (A.take i) w + w v))

variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks} {n : S12.Address} {l : ℕ}

section lists
variable {A : List ℕ} {v a : ℕ}

theorem mem_zip {b : ℕ} : (v, b) ∈ A.zipIdx ↔ A[b]? = some v := List.mem_zipIdx_iff_getElem?

theorem zip_take (A : List ℕ) (p : ℕ → Bool) (b : ℕ) (hp : ∀ i, p i = true ↔ i < b) : (A.zipIdx.filter fun q => p q.2).map Prod.fst = A.take b := by
  induction A using List.reverseRecOn with
  | nil => simp
  | append_singleton A v ih =>
    rw [List.zipIdx_append, List.filter_append, List.map_append, ih]
    simp only [List.zipIdx_singleton, zero_add]
    by_cases h : A.length < b
    · rw [List.filter_cons_of_pos (by simpa using (hp _).2 h)]
      rw [List.take_append, List.take_of_length_le h.le, List.take_of_length_le (by simp; omega)]; simp
    · rw [List.filter_cons_of_neg (by simpa using fun h' => h ((hp _).1 h'))]
      simp [List.take_append, show b - A.length = 0 by omega]

/-- **From oriented readings to the row.** -/
theorem row_of {kS kT : ℕ} {B : List ℕ} {b K : ℕ} {rev : Bool} (hrev : rev = decide (¬ (kS = 0 ↔ kT = 0)))
    (ha : A[a]? = some v) (hb : B[b]? = some v) (h : Near c x P m K (ori kT B b v) (ori kS A a v)) :
    Fair c x P m (K + 1) ((b : ℤ) - (if rev then -1 else 1) * a, fun w => total ((B.zipIdx.filter fun q => q.2 ≤ b).map Prod.fst) w +
      if rev then total ((A.zipIdx.filter fun q => q.2 < a).map Prod.fst) w else - total ((A.zipIdx.filter fun q => q.2 ≤ a).map Prod.fst) w) := by
  have e1 : ∀ (L : List ℕ) (i : ℕ), (L.zipIdx.filter fun q => q.2 ≤ i).map Prod.fst = L.take (i + 1) := fun L i =>
    zip_take L (fun j => decide (j ≤ i)) (i + 1) fun j => by simp
  have e2 : ∀ (L : List ℕ) (i : ℕ), (L.zipIdx.filter fun q => q.2 < i).map Prod.fst = L.take i := fun L i =>
    zip_take L (fun j => decide (j < i)) i fun j => by simp
  simp only [e1, e2, take_succ_total ha, take_succ_total hb]
  by_cases h1 : kS = 0 <;> by_cases h2 : kT = 0 <;> simp only [h1, h2, ori, iff_true, iff_false, not_true_eq_false, not_false_eq_true, decide_true, decide_false,
    ite_true, ite_false, Bool.false_eq_true] at hrev h <;> subst hrev
  · exact (h.mono (Nat.le_succ K)).congr (by simp [crn]) fun w _ => by simp [crn]; ring
  · exact (Fair.neg h).congr (by simp [crn]; ring) fun w _ => by simp [crn]; ring
  · exact (h.mono (Nat.le_succ K)).congr (by simp [crn]) fun w _ => by simp [crn]; ring
  · exact (Fair.neg h).congr (by simp; ring) fun w _ => by simp; ring

/-- At consumer position 0 the direction does not matter. -/
theorem row_zero {kS : ℕ} {F : List (ℕ × ℕ)} {K : ℕ} {rev : Bool} {X : Crd} (ha : A[a]? = some v) (hv : ∀ w ∈ P1630.even c x P m, w v = 0)
    (hF : ∀ w ∈ P1630.even c x P m, total ((F.filter fun q => q.2 ≤ 0).map Prod.fst) w = 0) (hX : Fair c x P m K X)
    (h : Near c x P m K X (ori kS A a v)) :
    Fair c x P m (K + 3) (((0 : ℕ) : ℤ) - (if rev then -1 else 1) * a, fun w => total ((F.filter fun q => q.2 ≤ 0).map Prod.fst) w +
      if rev then total ((A.zipIdx.filter fun q => q.2 < a).map Prod.fst) w else - total ((A.zipIdx.filter fun q => q.2 ≤ a).map Prod.fst) w) := by
  have e1 : ∀ (L : List ℕ) (i : ℕ), (L.zipIdx.filter fun q => q.2 ≤ i).map Prod.fst = L.take (i + 1) := fun L i =>
    zip_take L (fun j => decide (j ≤ i)) (i + 1) fun j => by simp
  have e2 : ∀ (L : List ℕ) (i : ℕ), (L.zipIdx.filter fun q => q.2 < i).map Prod.fst = L.take i := fun L i =>
    zip_take L (fun j => decide (j < i)) i fun j => by simp
  have h1 : Fair c x P m (K + 2) (ori kS A a v) := by
    have := hX.sub h
    rwa [sub_sub_cancel] at this
  simp only [e1, e2, take_succ_total ha]
  by_cases h2 : kS = 0 <;> cases rev <;> simp only [h2, ori, ite_true, ite_false, Bool.false_eq_true] at h1 ⊢
  · exact h1.neg.congr (by simp [crn]) fun w hw => by dsimp only; rw [hF w hw]; simp [crn, hv w hw]
  · exact (h1.mono (Nat.le_succ _)).congr (by simp [crn]) fun w hw => by dsimp only; rw [hF w hw]; simp [crn]
  · exact (h1.mono (Nat.le_succ _)).congr (by simp) fun w hw => by dsimp only; rw [hF w hw]; simp
  · exact h1.neg.congr (by simp) fun w hw => by dsimp only; rw [hF w hw]; simp [hv w hw]
end lists

end CriticalFK.P1684
