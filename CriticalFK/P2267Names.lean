import CriticalFK.P2267Good

/-! P2267: names. At every realization of a code with a good one (`Best`): a caller with a name has a piece at step 0 (`zero_named`), every step of it is served (`served`), and **every designated jump
cuts off a disk with a name** (`child_name`). At the good stage the name is given by the piece which holds a triangle of the disk; at the others the names are counted: they are born at designated jumps,
at different ones, and there are enough of them. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2267
open I01 S03 P873 P872 P865 P1514 P2244
open P866 (moves)

variable {x x₀ : PalmSample} {P P₀ : ℝ} {q : MosaicRequests} {m m₀ : MosaicMarks}

/-- A name strictly below another one belongs to a request. -/
theorem below_occurs {b : S12.Address} {s : ℕ} {k : S12.Address} (hk : Named q k) (hu : Under (child b s) k) : Occurs q k := by
  rcases hk with rfl | rfl | hk
  · have := hu.length.1; rw [child_length] at this; simp at this
  · have h1 := hu.length
    rw [child_length] at h1
    have hb : b = [] := List.length_eq_zero_iff.mp (by
      have h2 : b.length + 1 ≤ 1 := h1.1
      omega)
    subst hb
    have := h1.2
    simp [child] at this
  · exact hk

/-- At or below a name with a request there is a request which is not `fresh`. -/
theorem worker (A : Fine x P q m) {n} (h : Occurs q n) : ∃ (i : ℕ) (r : MosaicRequest), q[i]? = some r ∧ ¬ IsCentral r ∧ (∀ a, r ≠ .fresh a) ∧ Under n r.address := by
  obtain ⟨r, hr, hc, hu⟩ := h
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hr
  by_cases hf : ∃ a, r = .fresh a
  · obtain ⟨a, rfl⟩ := hf
    obtain ⟨-, -, -, -, -, r', hr', ha, h1, -, h2⟩ := (A.valid i _ hi).2.2.2
    obtain ⟨i', hi'⟩ := List.getElem?_of_mem hr'
    exact ⟨i', r', hi', (fun ⟨t, u, h⟩ => h2 t u h), (fun b hb => h1 (by rw [hb] at ha ⊢; exact congrArg _ ha)), by rw [ha]; exact hu⟩
  · exact ⟨i, r, hi, hc, fun a h => hf ⟨a, h⟩, hu⟩

theorem not_covered' (A : Adm x P q m) (S : Sit x P q m) {n a : S12.Address} {s i : ℕ} {r : MosaicRequest} (hn : Named q n) (hu : Under (child a s) n)
    (h : Covers x P m q i r a (birthStep x a s)) : False := by
  obtain ⟨i0, r0, h0, hc, hf, hu'⟩ := worker A.toFine (below_occurs hn hu)
  exact P1648.not_covered A S h0 hc hf (hu.trans hu') h

/-- **A caller with a name has a piece which begins at step 0, at every realization** (`P2244.Good.zero_piece` for names). -/
theorem zero_named (G : Good x₀ P₀ q m₀) (F : Full x₀ P₀ q m₀) {n : S12.Address} (hn : Named q n) :
    ∃ (i : ℕ) (r : MosaicRequest), q[i]? = some r ∧ moves r = true ∧ r.address = n ∧ ∀ x P m, firstAt x P m q i = 0 := by
  suffices h : ∃ (i : ℕ) (r : MosaicRequest), q[i]? = some r ∧ moves r = true ∧ r.address = n by
    obtain ⟨i, r, h1, h2, rfl⟩ := h
    exact G.zero_piece h1 h2
  obtain ⟨l, e, t, -, he, htr, h2, h3⟩ := G.sit.flag _ hn .zero trivial
  simp only [val] at h2 h3
  obtain ⟨cl, hcl⟩ := G.sit.caller hn
  rcases who G.adm G.sit (births_of G.sit G.adm.unique) hn (child_at hcl he htr) with ⟨i', r', hC⟩ | ⟨s, hs, hb, -⟩ | ⟨a, s, i', r', hs, hu, hC⟩ | ⟨i', r', hi', ha', hj', hf', -⟩
  · obtain ⟨t', hb⟩ := begins_of hC
    exact ⟨i', r', hC.1, hb.facts.1, hC.address⟩
  · exact absurd (h3 s hs hb) (F.birth n hn s hs)
  · exact (not_covered' G.adm G.sit hn hu hC).elim
  · exact ⟨i', r', hi', jump_moves hj', ha'⟩

theorem last_le {i : ℕ} : lastAt x P m q i ≤ (Finset.range q.length).sup (lastAt x P m q) := by
  by_cases hi : i < q.length
  · exact Finset.le_sup (f := lastAt x P m q) (Finset.mem_range.2 hi)
  · simp [lastAt, pieceAt, List.getElem?_eq_none (not_lt.1 hi)]

/-- **Every step of a caller with a name is served**: some piece has begun and goes on, or it is the last one. -/
theorem served (G : Good x₀ P₀ q m₀) (F : Full x₀ P₀ q m₀) (A : Adm x P q m) (hm : MarksSeparate q m) {n : S12.Address} (hn : Named q n) (l : ℕ) :
    ∃ (i : ℕ) (r : MosaicRequest), q[i]? = some r ∧ moves r = true ∧ r.address = n ∧ firstAt x P m q i ≤ l ∧ ((∃ t, r = .terminal n t) ∨ l < lastAt x P m q i) := by
  let T : Finset ℕ := (Finset.range q.length).filter fun i => ∃ r, q[i]? = some r ∧ moves r = true ∧ r.address = n ∧ firstAt x P m q i ≤ l
  have mem : ∀ {i r}, q[i]? = some r → moves r = true → r.address = n → firstAt x P m q i ≤ l → i ∈ T := fun h1 h2 h3 h4 =>
    Finset.mem_filter.2 ⟨Finset.mem_range.2 (List.getElem?_eq_some_iff.1 h1).1, _, h1, h2, h3, h4⟩
  obtain ⟨i0, r0, h1, h2, h3, h4⟩ := zero_named G F hn
  obtain ⟨i, hi, hmax⟩ := T.exists_max_image (firstAt x P m q) ⟨i0, mem h1 h2 h3 (by rw [h4]; exact Nat.zero_le _)⟩
  obtain ⟨-, r, k1, k2, k3, k4⟩ := Finset.mem_filter.1 hi
  refine ⟨i, r, k1, k2, k3, k4, ?_⟩
  by_cases ht : ∃ t, r = .terminal n t
  · exact .inl ht
  right
  by_contra hl
  have ht' : ∀ t, r ≠ .terminal r.address t := fun t h => ht ⟨t, k3 ▸ h⟩
  obtain ⟨i', r', a1, a2, a3, a4⟩ := G.next_piece k1 k2 ht'
  have e := a4 x P m A hm
  have := hmax i' (mem a1 a2 (a3.trans k3) (by omega))
  have := grow A.toFine k1 k2 ht'
  omega

/-- A caller with a name has a terminal. -/
theorem ended (G : Good x₀ P₀ q m₀) (F : Full x₀ P₀ q m₀) (A : Adm x P q m) (hm : MarksSeparate q m) {n : S12.Address} (hn : Named q n) :
    ∃ (i : ℕ) (t : MosaicTime), q[i]? = some (.terminal n t) := by
  obtain ⟨i, r, h1, -, -, -, ⟨t, rfl⟩ | h⟩ := served G F A hm hn ((Finset.range q.length).sup (lastAt x P m q))
  · exact ⟨i, t, h1⟩
  · exact absurd h (not_lt.2 last_le)

theorem caller_occurs (A : Fine x P q m) {n} (h : Occurs q n) : ∃ c, mosaicCaller x n = some c := by
  obtain ⟨r, hr, hc, hu⟩ := h
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hr
  obtain ⟨c, h1⟩ := caller_of (A.valid i r hi) hc
  obtain ⟨d, hd, -⟩ := under_some hu h1
  exact ⟨d, hd⟩

/-- **A child with a name is cut off by a designated jump**, at every realization. -/
theorem born_at (G : Good x₀ P₀ q m₀) (F : Full x₀ P₀ q m₀) (A : Adm x P q m) (hm : MarksSeparate q m) {n : S12.Address} {s : ℕ} (hs : Occurs q (child n s)) :
    ∃ (k : ℕ) (r : MosaicRequest), q[k]? = some r ∧ r.isJump = true ∧ r.address = n ∧ firstAt x P m q k = birthStep x n s := by
  have hn := named_parent hs
  obtain ⟨d, hd⟩ := caller_occurs A.toFine hs
  obtain ⟨e, c, hc, he, -, h1, -⟩ := birth_data hd
  obtain ⟨i, r, k1, k2, k3, k4, k5⟩ := served G F A hm hn (birthStep x n s)
  by_cases hj : r.isJump = true
  · refine ⟨i, r, k1, hj, k3, ?_⟩
    rcases k5 with ⟨t, rfl⟩ | k5
    · cases hj
    · rw [jump_last A.toFine k1 hj] at k5; omega
  exfalso
  have hC : Covers x P m q i r n (birthStep x n s) := by
    refine ⟨k1, ?_⟩
    rcases k5 with ⟨t, rfl⟩ | k5
    · exact .inr ⟨⟨t, rfl⟩, k4⟩
    · rcases kinds k2 with ⟨t, u, h⟩ | h | ⟨t, h⟩
      · exact .inl ⟨⟨t, u, k3 ▸ h⟩, k4, k5⟩
      · exact absurd h hj
      · exact .inr ⟨⟨t, k3 ▸ h⟩, k4⟩
  obtain ⟨i', t, h2⟩ := ended G F A hm (named_of_occurs hs)
  obtain ⟨z, hz, hpos⟩ := A.alive i' _ t h2
  have hz' : mosaicState x (child n s) (readMosaicPiece x P q m i' (.terminal (child n s) t)).first = some z := hz
  obtain ⟨b, -⟩ := P487.bd_exists z.disk.filling.2 (by omega) 0
  have b1 : z.disk.dart b ∈ range e.child.dart := h1 ▸ st_sub hd _ ⟨z, hz', b, rfl⟩
  have b2 := swallow_child hc (A.valid i r k1) hC he b1
  have b3 := (swallow_st hd (A.valid i' _ h2) le_rfl).1 ⟨z, hz', b, rfl⟩
  have hne : i ≠ i' := by
    rintro rfl
    have h3 := congrArg MosaicRequest.address (Option.some.inj (k1.symm.trans h2))
    rw [k3] at h3
    have h4 := congrArg List.length h3
    simp only [MosaicRequest.address, child_length] at h4
    omega
  exact Set.disjoint_left.1 (A.apart i r i' _ k1 h2 hne).1 b2 b3

/-- The jumps of one caller. -/
def jumpsOf (q : MosaicRequests) (n : S12.Address) : Finset ℕ := (Finset.range q.length).filter fun k => ∃ r, q[k]? = some r ∧ r.isJump = true ∧ r.address = n

theorem mem_jumps {n : S12.Address} {k : ℕ} : k ∈ jumpsOf q n ↔ ∃ r, q[k]? = some r ∧ r.isJump = true ∧ r.address = n := by
  refine ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2 ⟨?_, h⟩⟩
  obtain ⟨r, h, -⟩ := h
  exact Finset.mem_range.2 (List.getElem?_eq_some_iff.1 h).1

/-- At the good stage the piece which holds a triangle of the disk gives the name. -/
theorem name_good (G : Good x₀ P₀ q m₀) (F : Full x₀ P₀ q m₀) {k : ℕ} {r : MosaicRequest} (hk : q[k]? = some r) (hj : r.isJump = true) :
    ∃ s, Occurs q (child r.address s) ∧ birthStep x₀ r.address s = firstAt x₀ P₀ m₀ q k := by
  have A := G.adm.toFine
  obtain ⟨e, t, he, ht⟩ := F.flag k r hk hj
  have hn : Named q r.address := named_addr hk
  obtain ⟨c, hc⟩ := G.sit.caller hn
  rcases who G.adm G.sit (births_of G.sit G.adm.unique) hn (child_at hc he ht) with ⟨i', r', hC⟩ | ⟨s, hs, hb, -⟩ | ⟨a, s, i', r', hs, hu, hC⟩ | ⟨-, -, -, -, -, -, -, h⟩
  · exfalso
    obtain ⟨t', hb⟩ := begins_of hC
    have hi' := hC.1
    have hne : k ≠ i' := by rintro rfl; have h3 := hb.facts.2.1; rw [← Option.some.inj (hk.symm.trans hi'), hj] at h3; cases h3
    have hl := jump_last A hk hj
    have ha := hC.address
    obtain ⟨-, ⟨-, h1, h2⟩ | ⟨⟨u, h1⟩, h2⟩⟩ := hC
    · rcases tri A hk hi' (jump_moves hj) hb.facts.1 ha.symm hne with h | h | ⟨-, h, -⟩
      · omega
      · omega
      · rw [hb.facts.2.1] at h; cases h
    · rw [h1] at hi'
      have := (term_last A hk hi' (jump_moves hj) rfl hne).1
      omega
  · exact ⟨s, hs, hb⟩
  · exact (not_covered' G.adm G.sit hn hu hC).elim
  · exact absurd ht (h e he)

/-- **Every designated jump cuts off a disk with a name, at every realization.** -/
theorem child_name (G : Good x₀ P₀ q m₀) (F : Full x₀ P₀ q m₀) (A : Adm x P q m) (hm : MarksSeparate q m) {k : ℕ} {r : MosaicRequest} (hk : q[k]? = some r) (hj : r.isJump = true) :
    ∃ s, Occurs q (child r.address s) ∧ birthStep x r.address s = firstAt x P m q k := by
  set n := r.address with hn
  let N := (births_finite q n).toFinset
  let K := jumpsOf q n
  have hN : ∀ {s}, s ∈ N ↔ Occurs q (child n s) := (births_finite q n).mem_toFinset
  -- as many steps as at the good stage, or fewer
  have c1 : (K.image (firstAt x P m q)).card ≤ (K.image (firstAt x₀ P₀ m₀ q)).card := by
    have ch : ∀ l ∈ K.image (firstAt x P m q), ∃ k ∈ K, firstAt x P m q k = l := fun l hl => Finset.mem_image.1 hl
    choose! g g1 g2 using ch
    refine Finset.card_le_card_of_injOn (fun l => firstAt x₀ P₀ m₀ q (g l)) (fun l hl => Finset.mem_image_of_mem _ (g1 l hl)) fun l hl l' hl' h => ?_
    obtain ⟨r1, a1, a2, a3⟩ := mem_jumps.1 (g1 l hl)
    obtain ⟨r2, b1, b2, b3⟩ := mem_jumps.1 (g1 l' hl')
    rw [← g2 l hl, ← g2 l' hl']
    exact G.eq_all a1 b1 (jump_moves a2) (jump_moves b2) (a3.trans b3.symm) h A hm
  -- every one of these has a name
  have c2 : (K.image (firstAt x₀ P₀ m₀ q)).card ≤ N.card := by
    refine (Finset.card_le_card fun l hl => ?_).trans (Finset.card_image_le (s := N) (f := birthStep x₀ n))
    obtain ⟨k', hk', rfl⟩ := Finset.mem_image.1 hl
    obtain ⟨r', a1, a2, a3⟩ := mem_jumps.1 hk'
    obtain ⟨s, h1, h2⟩ := name_good G F a1 a2
    rw [a3] at h1 h2
    exact Finset.mem_image.2 ⟨s, hN.2 h1, h2⟩
  -- different names, different steps
  have inj : Set.InjOn (birthStep x n) N := by
    intro s hs s' hs' hb
    have hs := hN.1 hs
    have hs' := hN.1 hs'
    obtain ⟨d, hd⟩ := caller_occurs A.toFine hs
    obtain ⟨d', hd'⟩ := caller_occurs A.toFine hs'
    obtain ⟨e, -, -, he, h1, -⟩ := birth_data hd
    obtain ⟨e', -, -, he', h1', -⟩ := birth_data hd'
    rw [hb, he'] at he
    cases he
    exact child_inj (A.unique _ _ hs hs' _ _ hd hd' (by rw [h1, h1']))
  have sub : N.image (birthStep x n) ⊆ K.image (firstAt x P m q) := fun l hl => by
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hl
    obtain ⟨k', r', a1, a2, a3, a4⟩ := born_at G F A hm (hN.1 hs)
    exact Finset.mem_image.2 ⟨k', mem_jumps.2 ⟨r', a1, a2, a3⟩, a4⟩
  have e := Finset.eq_of_subset_of_card_le sub (by rw [Finset.card_image_of_injOn inj]; exact c1.trans c2)
  have h : firstAt x P m q k ∈ N.image (birthStep x n) := e ▸ Finset.mem_image_of_mem _ (mem_jumps.2 ⟨r, hk, hj, hn.symm⟩)
  obtain ⟨s, hs, h⟩ := Finset.mem_image.1 h
  exact ⟨s, hN.1 hs, h⟩

end CriticalFK.P2267
