import CriticalFK.P865Owner

/-! P865: the slices of one designated ring are a partition of its outer bases: sums over the
slices give the outer and the inner length of the ring, on every admissible realization. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P865
open I01 S03 P873 P872

variable {x : PalmSample} {P : ℝ} {q : MosaicRequests} {m : MosaicMarks}

theorem mem_rings {n : S12.Address} {i : ℕ} :
    i ∈ rings q n ↔ ∃ r, q[i]? = some r ∧ isRing r = true ∧ r.address = n := by
  refine ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨?_, h⟩⟩
  obtain ⟨r, hr, -⟩ := h
  exact Finset.mem_range.mpr (List.getElem?_eq_some_iff.mp hr).1

theorem ring_full (A : Adm x P q m) {n : S12.Address} {i0} (h0 : i0 ∈ rings q n) {e side runs}
    (he : (mosaicTrace x n)[firstAt x P m q i0]? = some e) (hs : e.step = .face side runs) {o : ℕ}
    (ho : o < runs.length) : ∃ i r, q[i]? = some r ∧ isRing r = true ∧ r.address = n ∧
      firstAt x P m q i = firstAt x P m q i0 ∧
      (readMosaicPiece x P q m i r).outerStart ≤ o ∧ o < (readMosaicPiece x P q m i r).outerStop := by
  obtain ⟨r0, hq0, hr0, rfl⟩ := mem_rings.mp h0
  rw [firstAt_eq hq0] at he ⊢
  obtain ⟨c, e', z, -, -, hc, he', hz, -⟩ := ring_read hr0 (A.valid i0 r0 hq0)
  obtain rfl := Option.some.inj (he.symm.trans he')
  obtain ⟨z', hz', hpe, hx, -, -⟩ := step_data hc he
  obtain rfl := Option.some.inj (hz.symm.trans hz')
  obtain ⟨t, ht⟩ := ring_letter hpe hx hs ho
  have hct := ht ⟨P874.centre, rfl⟩
  obtain ⟨i, r, hi, hcell⟩ := A.cover (centreOf x t)
  have hown := exposed_at hc he hz (t := t) (by
    unfold exposedOperation
    rw [hs]
    exact Or.inl (slice_outer hs _ _ hct))
  obtain ⟨h1, h2, h3⟩ := owner A hq0 hr0 he hown hi hcell
  refine ⟨i, r, hi, h1, h2, by rw [firstAt_eq hi, h3], ?_⟩
  obtain ⟨c2, e2, z2, side2, runs2, -, he2, hz2, -, -, hs2, -, -, h⟩ := ring_read h1 (A.valid i r hi)
  rw [h3, h2] at he2 hz2
  obtain rfl := Option.some.inj (he.symm.trans he2)
  obtain rfl := Option.some.inj (hz.symm.trans hz2)
  rw [hs] at hs2
  cases hs2
  rcases h with h | ⟨h4, h5, -⟩
  · rw [h] at hcell
    obtain ⟨o', a1, a2, a3, a4⟩ := slice_letter hx hpe.1.1 hct hcell
    exact ⟨by omega, by omega⟩
  · omega

/-- The outer bases of slice number `i`. -/
def span (x : PalmSample) (P : ℝ) (m : MosaicMarks) (q : MosaicRequests) (i : ℕ) : Finset ℕ :=
  ((pieceAt x P m q i).map fun p => Finset.Ico p.outerStart p.outerStop).getD ∅

theorem span_eq {i r} (h : q[i]? = some r) : span x P m q i =
    Finset.Ico (readMosaicPiece x P q m i r).outerStart (readMosaicPiece x P q m i r).outerStop := by
  simp [span, pieceAt, h]

theorem ring_sum (A : Adm x P q m) {n : S12.Address} {i0} (h0 : i0 ∈ rings q n) {e side runs}
    (he : (mosaicTrace x n)[firstAt x P m q i0]? = some e) (hs : e.step = .face side runs) (f : ℕ → ℤ) :
    ∑ i ∈ (rings q n).filter (fun i => firstAt x P m q i = firstAt x P m q i0), ∑ o ∈ span x P m q i, f o =
      ∑ o ∈ Finset.range runs.length, f o := by
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr (Finset.ext fun o => ⟨fun h => ?_, fun h => ?_⟩) fun _ _ => rfl
    · obtain ⟨i, hi, ho⟩ := Finset.mem_biUnion.mp h
      obtain ⟨hi, hf⟩ := Finset.mem_filter.mp hi
      obtain ⟨r, hr, h1, rfl⟩ := mem_rings.mp hi
      obtain ⟨-, e2, -, side2, runs2, -, he2, -, -, -, hs2, -, h4, -⟩ := ring_read h1 (A.valid i r hr)
      rw [← firstAt_eq hr, hf, he] at he2
      obtain rfl := Option.some.inj he2
      rw [hs] at hs2; cases hs2
      rw [span_eq hr] at ho
      exact Finset.mem_range.mpr ((Finset.mem_Ico.mp ho).2.trans_le h4)
    · obtain ⟨i, r, hr, h1, h2, h3, h4, h5⟩ := ring_full A h0 he hs (Finset.mem_range.mp h)
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨mem_rings.mpr ⟨r, hr, h1, h2⟩, h3⟩,
        by rw [span_eq hr]; exact Finset.mem_Ico.mpr ⟨h4, h5⟩⟩
  · intro i hi j hj hij
    obtain ⟨hi, hf⟩ := Finset.mem_filter.mp hi
    obtain ⟨hj, hf'⟩ := Finset.mem_filter.mp hj
    obtain ⟨r, hr, h1, h2⟩ := mem_rings.mp hi
    obtain ⟨r', hr', h1', h2'⟩ := mem_rings.mp hj
    have := (compete A.toFine hr' h1' hr (h2.trans h2'.symm) hij).2.2 h1
      (by rw [← firstAt_eq hr, ← firstAt_eq hr', hf, hf'])
    simp only [Function.onFun, span_eq hr, span_eq hr']
    refine Finset.disjoint_left.mpr fun o ho ho' => ?_
    have a := Finset.mem_Ico.mp ho
    have b := Finset.mem_Ico.mp ho'
    omega

theorem outerAt_span (i : ℕ) : outerAt x P m q i = ∑ _o ∈ span x P m q i, (1 : ℤ) := by
  unfold outerAt span
  cases pieceAt x P m q i <;> simp [MosaicPiece.outerCount]

theorem take_drop_sum (l : List ℕ) (a b : ℕ) :
    (((l.drop a).take (b - a)).sum : ℤ) = ∑ o ∈ Finset.Ico a b, ((l[o]?.getD 0 : ℕ) : ℤ) := by
  rcases Nat.le_total a b with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    clear h
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Finset.sum_range_succ, ← ih, List.take_add_one, List.sum_append, List.getElem?_drop]
      cases l[a+d]? <;> simp
  · simp [Nat.sub_eq_zero_of_le h, Finset.Ico_eq_empty_of_le h]

theorem list_sum (l : List ℕ) : ((l.sum : ℕ) : ℤ) = ∑ o ∈ Finset.range l.length, ((l[o]?.getD 0 : ℕ) : ℤ) := by
  have := take_drop_sum l 0 l.length
  simpa using this

/-- **Outer and inner length of a ring** from its slices. -/
theorem ring_lengths (A : Adm x P q m) {n : S12.Address} {i0} (h0 : i0 ∈ rings q n) {e side runs}
    (he : (mosaicTrace x n)[firstAt x P m q i0]? = some e) (hs : e.step = .face side runs) :
    ∑ i ∈ (rings q n).filter (fun i => firstAt x P m q i = firstAt x P m q i0), outerAt x P m q i = runs.length ∧
    ∑ i ∈ (rings q n).filter (fun i => firstAt x P m q i = firstAt x P m q i0), innerAt x P m q i = runs.sum := by
  constructor
  · simp only [outerAt_span]
    rw [ring_sum A h0 he hs]; simp
  · rw [list_sum, ← ring_sum A h0 he hs]
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨hi, hf⟩ := Finset.mem_filter.mp hi
    obtain ⟨r, hr, h1, rfl⟩ := mem_rings.mp hi
    obtain ⟨-, e2, -, side2, runs2, -, he2, -, hev, -, hs2, -, -, -⟩ := ring_read h1 (A.valid i r hr)
    rw [← firstAt_eq hr, hf, he] at he2
    obtain rfl := Option.some.inj he2
    rw [span_eq hr, ← take_drop_sum]
    simp only [innerAt, pieceAt, hr, Option.map_some, Option.getD_some, MosaicPiece.innerCount, request_eq, hev,
      List.head?_cons, hs, MosaicPiece.outerCount]
    cases r <;> simp [isRing] at h1 ⊢

end CriticalFK.P865
