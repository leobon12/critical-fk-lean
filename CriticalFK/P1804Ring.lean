import CriticalFK.P1804Place

/-! P1804: the place where a slice of a ring begins is a sum over the slices before it, and these are the same slices in every realization (`ring_place`,
`central_place`). Whether the inner side of a slice is empty is read from `c.ports` (`empty_same`), so it does not depend on the realization either. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1804
open I01 S08 S03 P799 P873 P872 P866 P1649 P1514
open P865 hiding reqs
open P965 (arc innerBefore)

variable {x : PalmSample} {P : ℝ} {m : MosaicMarks} {n a : S12.Address} {c : FiniteChartCode}

/-! ### Which interfaces are empty -/

theorem row_empty {bs : List (List ℕ)} {a : List ℕ} (ha : a ∈ bs) :
    a = [] ↔ ∀ o ∈ (P965.allEnds bs).map (P965.entry bs a), o = none := by
  constructor
  · rintro rfl o ho
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 ho
    simp [P965.entry]
  · intro h
    cases a with
    | nil => rfl
    | cons v t =>
      have hv : v ∈ P965.allEnds bs := by
        unfold P965.allEnds
        rw [List.mem_dedup]
        exact List.mem_flatMap.2 ⟨_, ha, by simp⟩
      have := h _ (List.mem_map_of_mem hv)
      unfold P965.entry at this
      rw [ite_eq_left (List.mem_filter.2 ⟨List.mem_cons_self, by simpa using hv⟩)] at this
      cases this

theorem signature_empty {ι : Type} {L : List ι} {f f' : ι → List ℕ} (h : portSignature (L.map f) = portSignature (L.map f')) {p : ι} (hp : p ∈ L) :
    f p = [] ↔ f' p = [] := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hp
  rw [P965.signature_eq, P965.signature_eq] at h
  have h1 := congrArg (·[i]?) h
  simp only [List.getElem?_map, hi, Option.map_some, Option.some.injEq] at h1
  rw [row_empty (List.mem_map_of_mem hp), row_empty (List.mem_map_of_mem hp), h1]

/-- An output interface is empty in all realizations or in none. -/
theorem empty_same {x' P' m'} (hx : c.Realized x P m) (hx' : c.Realized x' P' m') {i y : ℕ} (hi : i < (reqs c).length) (hy : y = 0 ∨ y = 1) :
    chartInterface x P c.key.requests m (i, true, y) = [] ↔ chartInterface x' P' c.key.requests m' (i, true, y) = [] := by
  have e := (congrArg FiniteChartCode.ports hx.2).trans (congrArg FiniteChartCode.ports hx'.2).symm
  have := signature_empty e (List.mem_append_left _ (P1629.port_range hi true hy))
  simpa using this

/-! ### Intervals which follow each other -/

theorem cut_sum {T : Finset ℕ} {a b : ℕ → ℕ} (hab : ∀ j ∈ T, a j < b j) (hd : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → b i ≤ a j ∨ b j ≤ a i) {U V : ℕ} (hUV : U ≤ V)
    (hin : ∀ j ∈ T, U ≤ a j ∧ b j ≤ V) (hcov : ∀ o, U ≤ o → o < V → ∃ j ∈ T, a j ≤ o ∧ o < b j) (F : ℕ → ℤ) :
    ∑ j ∈ T, (F (b j) - F (a j)) = F V - F U := by
  rw [← Finset.sum_Ico_sub F hUV]
  have h1 : ∀ j ∈ T, F (b j) - F (a j) = ∑ o ∈ Finset.Ico (a j) (b j), (F (o + 1) - F o) := fun j hj =>
    (Finset.sum_Ico_sub F (hab j hj).le).symm
  rw [Finset.sum_congr rfl h1, ← Finset.sum_biUnion]
  · refine Finset.sum_congr (Finset.ext fun o => ?_) fun _ _ => rfl
    rw [Finset.mem_biUnion, Finset.mem_Ico]
    constructor
    · rintro ⟨j, hj, ho⟩
      have := hin j hj
      rw [Finset.mem_Ico] at ho
      omega
    · rintro ⟨h2, h3⟩
      obtain ⟨j, hj, h4, h5⟩ := hcov o h2 h3
      exact ⟨j, hj, Finset.mem_Ico.2 ⟨h4, h5⟩⟩
  · intro i hi j hj hij
    refine Finset.disjoint_left.2 fun o h2 h3 => ?_
    rw [Finset.mem_Ico] at h2 h3
    have := hd i hi j hj hij
    omega

/-- The intervals before and after one of them. -/
theorem before_after {T : Finset ℕ} {a b : ℕ → ℕ} (hab : ∀ j ∈ T, a j < b j) (hd : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → b i ≤ a j ∨ b j ≤ a i) {N : ℕ}
    (hin : ∀ j ∈ T, b j ≤ N) (hcov : ∀ o < N, ∃ j ∈ T, a j ≤ o ∧ o < b j) {i : ℕ} (hi : i ∈ T) (F : ℕ → ℤ) :
    ∑ j ∈ T.filter (fun j => a j < a i), (F (b j) - F (a j)) = F (a i) - F 0 ∧
    ∑ j ∈ T.filter (fun j => a i < a j), (F (b j) - F (a j)) = F N - F (b i) := by
  have h0 := hab i hi
  constructor
  · refine cut_sum (fun j hj => hab j (Finset.mem_filter.1 hj).1) (fun j hj k hk => hd j (Finset.mem_filter.1 hj).1 k (Finset.mem_filter.1 hk).1)
      (Nat.zero_le _) (fun j hj => ⟨Nat.zero_le _, ?_⟩) (fun o _ ho => ?_) F
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hj
      have := hd j h1 i hi (by rintro rfl; omega)
      omega
    · obtain ⟨j, hj, h1, h2⟩ := hcov o (by have := hin i hi; omega)
      exact ⟨j, Finset.mem_filter.2 ⟨hj, by omega⟩, h1, h2⟩
  · refine cut_sum (fun j hj => hab j (Finset.mem_filter.1 hj).1) (fun j hj k hk => hd j (Finset.mem_filter.1 hj).1 k (Finset.mem_filter.1 hk).1)
      (hin i hi) (fun j hj => ⟨?_, hin j (Finset.mem_filter.1 hj).1⟩) (fun o h1 ho => ?_) F
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hj
      have := hd j h1 i hi (by rintro rfl; omega)
      have := hab j h1
      omega
    · obtain ⟨j, hj, h2, h3⟩ := hcov o ho
      refine ⟨j, Finset.mem_filter.2 ⟨hj, ?_⟩, h2, h3⟩
      by_cases hij : j = i
      · subst hij; omega
      · have := hd j hj i hi hij; omega

/-! ### Slices -/

/-- Begin and end of the slice number `i`. -/
def st (x : PalmSample) (P : ℝ) (m : MosaicMarks) (q : MosaicRequests) (i : ℕ) : ℕ := ((pieceAt x P m q i).map (·.outerStart)).getD 0
def sp (x : PalmSample) (P : ℝ) (m : MosaicMarks) (q : MosaicRequests) (i : ℕ) : ℕ := ((pieceAt x P m q i).map (·.outerStop)).getD 0

theorem st_eq {q : MosaicRequests} {i r} (h : q[i]? = some r) : st x P m q i = (readMosaicPiece x P q m i r).outerStart := by simp [st, pieceAt, h]
theorem sp_eq {q : MosaicRequests} {i r} (h : q[i]? = some r) : sp x P m q i = (readMosaicPiece x P q m i r).outerStop := by simp [sp, pieceAt, h]

theorem outer_diff {q : MosaicRequests} {i r} (h : q[i]? = some r) (hlt : st x P m q i < sp x P m q i) :
    outerAt x P m q i = (sp x P m q i : ℤ) - st x P m q i := by
  simp only [outerAt, pieceAt, h, Option.map_some, Option.getD_some, MosaicPiece.outerCount]
  rw [st_eq h, sp_eq h] at *
  omega

theorem inner_ring {q : MosaicRequests} {i r} (h : q[i]? = some r) (hr : isRing r = true) (hv : (readMosaicPiece x P q m i r).Valid P q m) {e side runs}
    (he : (mosaicTrace x r.address)[firstAt x P m q i]? = some e) (hs : e.step = .face side runs) :
    innerAt x P m q i = ((runs.take (sp x P m q i)).sum : ℤ) - (runs.take (st x P m q i)).sum := by
  obtain ⟨-, e2, -, side2, runs2, -, he2, -, hev, -, hs2, hlt, -⟩ := ring_read hr hv
  rw [firstAt_eq h, he2] at he
  cases he
  cases hs2.symm.trans hs
  have h1 : innerAt x P m q i = (((runs.drop (st x P m q i)).take (sp x P m q i - st x P m q i)).sum : ℕ) := by
    simp only [st_eq h, sp_eq h, innerAt, pieceAt, h, Option.map_some, Option.getD_some, MosaicPiece.innerCount, request_eq, hev, List.head?_cons, hs,
      MosaicPiece.outerCount]
    cases r <;> simp [isRing] at hr ⊢
  rw [h1, st_eq h, sp_eq h]
  have h2 : runs.take (readMosaicPiece x P q m i r).outerStop = runs.take (readMosaicPiece x P q m i r).outerStart ++
      (runs.drop (readMosaicPiece x P q m i r).outerStart).take ((readMosaicPiece x P q m i r).outerStop - (readMosaicPiece x P q m i r).outerStart) := by
    rw [← List.take_add]; congr 1; omega
  rw [h2, List.sum_append]; push_cast; ring

/-- The slices of the ring of slice `i0`, before and after slice `i0`, in one realization. -/
theorem ring_parts {q : MosaicRequests} (A : Adm x P q m) {n : S12.Address} {i0} (h0 : i0 ∈ rings q n) {e side runs}
    (he : (mosaicTrace x n)[firstAt x P m q i0]? = some e) (hs : e.step = .face side runs) :
    let T := (rings q n).filter fun j => firstAt x P m q j = firstAt x P m q i0
    (st x P m q i0 : ℤ) = ∑ j ∈ T.filter (fun j => st x P m q j < st x P m q i0), outerAt x P m q j ∧
    ((runs.take (st x P m q i0)).sum : ℤ) = ∑ j ∈ T.filter (fun j => st x P m q j < st x P m q i0), innerAt x P m q j ∧
    (runs.sum : ℤ) - (runs.take (sp x P m q i0)).sum = ∑ j ∈ T.filter (fun j => st x P m q i0 < st x P m q j), innerAt x P m q j ∧
    st x P m q i0 < sp x P m q i0 ∧ sp x P m q i0 ≤ runs.length := by
  intro T
  have data : ∀ j ∈ T, ∃ r, q[j]? = some r ∧ isRing r = true ∧ r.address = n ∧ firstAt x P m q j = firstAt x P m q i0 ∧
      st x P m q j < sp x P m q j ∧ sp x P m q j ≤ runs.length := by
    intro j hj
    obtain ⟨hj, hf⟩ := Finset.mem_filter.1 hj
    obtain ⟨r, hr, h1, rfl⟩ := mem_rings.1 hj
    obtain ⟨-, e2, -, side2, runs2, -, he2, -, -, -, hs2, hlt, hle, -⟩ := ring_read h1 (A.valid j r hr)
    rw [← firstAt_eq hr, hf, he] at he2
    cases he2
    cases hs2.symm.trans hs
    exact ⟨r, hr, h1, rfl, hf, by rw [st_eq hr, sp_eq hr]; exact hlt, by rw [sp_eq hr]; exact hle⟩
  have hi : i0 ∈ T := Finset.mem_filter.2 ⟨h0, rfl⟩
  have B := before_after (T := T) (a := st x P m q) (b := sp x P m q) (N := runs.length) (fun j hj => (data j hj).choose_spec.2.2.2.2.1)
    (fun i hi j hj hij => by
      obtain ⟨r, hr, h1, h2, h3, -⟩ := data i hi
      obtain ⟨r', hr', h1', h2', h3', -⟩ := data j hj
      have := (compete A.toFine hr' h1' hr (h2.trans h2'.symm) hij).2.2 h1 (by rw [← firstAt_eq hr, ← firstAt_eq hr', h3, h3'])
      rw [st_eq hr, st_eq hr', sp_eq hr, sp_eq hr']
      omega)
    (fun j hj => (data j hj).choose_spec.2.2.2.2.2)
    (fun o ho => by
      obtain ⟨j, r, hr, h1, h2, h3, h4, h5⟩ := ring_full A h0 he hs ho
      exact ⟨j, Finset.mem_filter.2 ⟨mem_rings.2 ⟨r, hr, h1, h2⟩, h3⟩, by rw [st_eq hr]; exact h4, by rw [sp_eq hr]; exact h5⟩) hi
  have inn : ∀ j ∈ T, innerAt x P m q j = ((runs.take (sp x P m q j)).sum : ℤ) - (runs.take (st x P m q j)).sum := by
    intro j hj
    obtain ⟨r, hr, h1, rfl, h3, -⟩ := data j hj
    exact inner_ring hr h1 (A.valid j r hr) (h3 ▸ he) hs
  have out : ∀ j ∈ T, outerAt x P m q j = (sp x P m q j : ℤ) - st x P m q j := fun j hj => by
    obtain ⟨r, hr, -, -, -, h, -⟩ := data j hj
    exact outer_diff hr h
  obtain ⟨-, -, -, -, -, h5, h6⟩ := data i0 hi
  refine ⟨?_, ?_, ?_, h5, h6⟩
  · rw [Finset.sum_congr rfl fun j hj => out j (Finset.mem_filter.1 hj).1, (B fun o => (o : ℤ)).1]; simp
  · rw [Finset.sum_congr rfl fun j hj => inn j (Finset.mem_filter.1 hj).1, (B fun o => ((runs.take o).sum : ℤ)).1]; simp
  · rw [Finset.sum_congr rfl fun j hj => inn j (Finset.mem_filter.1 hj).1, (B fun o => ((runs.take o).sum : ℤ)).2]; simp

end CriticalFK.P1804
