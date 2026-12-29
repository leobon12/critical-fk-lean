import CriticalFK.P2128Rigid
import CriticalFK.P2128Word
import CriticalFK.P84Words
import CriticalFK.P865Affine

/-! P2128: two slices of rings with the same letters are the same picture (`rigid_slice`). Exceptions: places whose neighbours in the list are not their neighbours in the ring (`Bad`), and the root. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2128
open I01 S03 S08 P1856 P2051

section place
variable {N : ℕ}

/-- The neighbours in the list are the neighbours in the ring. -/
def Mid (J : List (Fin N)) (n : ℕ) : Prop := ∃ (m : ℕ) (i j l : Fin N), n = m+1 ∧ J[m]? = some i ∧ J[m+1]? = some j ∧ J[m+2]? = some l ∧ j = cyclicNext i ∧ l = cyclicNext j
def Bad (J : List (Fin N)) : Set ℕ := {n | n < J.length ∧ ¬ Mid J n}

/-- In a piece of the ring only the ends are bad; if one letter is moved to the front, a few more places. -/
theorem bad_head {I : List (Fin N)} (hI : ∀ (n : ℕ) i j, I[n]? = some i → I[n+1]? = some j → j = cyclicNext i) (q : Fin N → Prop) [DecidablePred q] (h1 : ∀ i ∈ I, ∀ j ∈ I, q i → q j → i = j) (hn : I.Nodup) :
    (Bad (I.filter (fun i => q i) ++ I.filter fun i => ¬ q i)).encard ≤ 5 := by
  have good (J : List (Fin N)) (s : Finset ℕ) (h : ∀ n < J.length, n ∉ s → Mid J n) (hs : s.card ≤ 5) : (Bad J).encard ≤ 5 := by
    refine (encard_le_encard (t := (s : Set ℕ)) fun n hn => ?_).trans ?_
    · by_contra h'; exact hn.2 (h n hn.1 (by simpa using h'))
    · rw [encard_coe_eq_coe_finsetCard]; exact_mod_cast hs
  by_cases hq : ∃ c ∈ I, q c
  · obtain ⟨c, hc, qc⟩ := hq
    obtain ⟨A, B, rfl⟩ := List.append_of_mem hc
    have hA : ∀ i ∈ A, ¬ q i := fun i hi qi => by
      have := h1 i (by simp [hi]) c hc qi qc
      subst this
      simp [List.nodup_append] at hn
      exact (hn.2.2 _ hi).1 rfl
    have hB : ∀ i ∈ B, ¬ q i := fun i hi qi => by
      have := h1 i (by simp [hi]) c hc qi qc
      subst this
      simp [List.nodup_append] at hn
      exact hn.2.1.1 hi
    have e : (A ++ c :: B).filter (fun i => q i) ++ (A ++ c :: B).filter (fun i => ¬ q i) = c :: (A ++ B) := by
      rw [List.filter_append, List.filter_append, List.filter_cons_of_pos (by simpa using qc), List.filter_cons_of_neg (by simpa using qc), List.filter_eq_nil_iff.2 (by simpa using hA),
        List.filter_eq_nil_iff.2 (by simpa using hB), List.filter_eq_self.2 (by simpa using hA), List.filter_eq_self.2 (by simpa using hB)]
      rfl
    rw [e]
    refine good _ {0,1,A.length,A.length+1,A.length+B.length} (fun n hn hs => ?_) (Finset.card_le_five)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
    simp only [List.length_cons, List.length_append] at hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m+2 := ⟨n-2, by omega⟩
    rcases Nat.lt_or_ge (m+2) A.length with h | h
    · have g (l : ℕ) (hl : l < A.length) : (c :: (A ++ B))[l+1]? = some A[l] ∧ (A ++ c :: B)[l]? = some A[l] := by
        rw [List.getElem?_cons_succ, List.getElem?_append_left hl, List.getElem?_append_left hl, List.getElem?_eq_getElem hl]; exact ⟨rfl, rfl⟩
      exact ⟨m+1, _, _, _, rfl, (g m (by omega)).1, (g (m+1) (by omega)).1, (g (m+2) h).1, hI m _ _ (g m (by omega)).2 (g (m+1) (by omega)).2, hI (m+1) _ _ (g (m+1) (by omega)).2 (g (m+2) h).2⟩
    · obtain ⟨b, rfl⟩ : ∃ b, m = A.length + b := ⟨m - A.length, by omega⟩
      have g (l : ℕ) (hl : l < B.length) : (c :: (A ++ B))[A.length+l+1]? = some B[l] ∧ (A ++ c :: B)[A.length+l+1]? = some B[l] := by
        rw [List.getElem?_cons_succ, List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), show A.length + l + 1 - A.length = l + 1 by omega, List.getElem?_cons_succ,
          Nat.add_sub_cancel_left, List.getElem?_eq_getElem hl]; exact ⟨rfl, rfl⟩
      exact ⟨A.length+b+1, _, _, _, rfl, (g b (by omega)).1, (g (b+1) (by omega)).1, (g (b+2) (by omega)).1, hI (A.length+b+1) _ _ (g b (by omega)).2 (g (b+1) (by omega)).2,
        hI (A.length+b+2) _ _ (g (b+1) (by omega)).2 (g (b+2) (by omega)).2⟩
  · push Not at hq
    have e : I.filter (fun i => q i) ++ I.filter (fun i => ¬ q i) = I := by
      rw [List.filter_eq_nil_iff.2 (by simpa using hq), List.filter_eq_self.2 (by simpa using hq)]; rfl
    rw [e]
    refine good _ {0,I.length-1} (fun n hn hs => ?_) (Finset.card_le_two.trans (by omega))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
    obtain ⟨m, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
    have g (l : ℕ) (hl : l < I.length) := List.getElem?_eq_getElem hl
    exact ⟨m, _, _, _, rfl, g m (by omega), g (m+1) hn, g (m+2) (by omega), hI m _ _ (g m (by omega)) (g (m+1) hn), hI (m+1) _ _ (g (m+1) hn) (g (m+2) (by omega))⟩

/-- Consecutive elements of a convex set of letters. -/
theorem convex_next {P : Fin N → Prop} [DecidablePred P] (hP : ∀ i j l, i ≤ j → j ≤ l → P i → P l → P j) (n : ℕ) (i j) (h1 : ((List.finRange N).filter fun i => P i)[n]? = some i)
    (h2 : ((List.finRange N).filter fun i => P i)[n+1]? = some j) : j = cyclicNext i := by
  set I := (List.finRange N).filter fun i => P i with hI
  have hs : I.Pairwise (· < ·) := (List.pairwise_lt_finRange _).filter _
  have mem {l} : l ∈ I ↔ P l := by simp [hI]
  obtain ⟨a1, rfl⟩ := List.getElem?_eq_some_iff.1 h1
  obtain ⟨a2, rfl⟩ := List.getElem?_eq_some_iff.1 h2
  have h3 : I[n] < I[n+1] := List.pairwise_iff_getElem.1 hs _ _ _ _ (Nat.lt_succ_self n)
  have h4 : I[n].val + 1 < N := by have := I[n+1].isLt; have : I[n].val < I[n+1].val := h3; omega
  have e : cyclicNext I[n] = ⟨I[n].val+1, h4⟩ := Fin.ext (Nat.mod_eq_of_lt h4)
  rw [e]
  have h5 : (⟨I[n].val+1, h4⟩ : Fin N) ≤ I[n+1] := h3
  have h6 : (⟨I[n].val+1, h4⟩ : Fin N) ∈ I := mem.2 (hP _ _ _ (Fin.le_def.2 (Nat.le_succ _)) h5 (mem.1 (List.getElem_mem _)) (mem.1 (List.getElem_mem _)))
  obtain ⟨l, hl, h7⟩ := List.getElem_of_mem h6
  rw [← h7]
  have k1 : n < l := by
    by_contra h
    rcases (not_lt.1 h).eq_or_lt with rfl | h
    · have := congrArg Fin.val h7; simp at this
    · have : I[l] < I[n] := List.pairwise_iff_getElem.1 hs _ _ _ _ h
      rw [h7] at this
      have : I[n].val + 1 < I[n].val := this
      omega
  rcases (show n+1 ≤ l from k1).eq_or_lt with h | h
  · subst h; rfl
  · have : I[n+1] < I[l] := List.pairwise_iff_getElem.1 hs _ _ _ _ h
    rw [h7] at this
    exact absurd h5 (not_le.2 this)

/-- The place of a letter among the letters of its kind. -/
theorem filter_place {α : Type} {J : List α} (hJ : J.Nodup) {q : α → Bool} {n p : ℕ} {j : α} (hj : J[n]? = some j) :
    (J.filter q)[p]? = some j ↔ q j = true ∧ p = ((J.map q).take n).count true := by
  have e : ((J.map q).take n).count true = ((J.take n).filter q).length := by
    rw [← List.map_take, ← List.countP_eq_length_filter, List.count, List.countP_map]
    exact List.countP_congr fun a _ => by simp
  rw [e]
  have h0 (h : q j = true) := P865.filter_get q J hj h
  constructor
  · intro h
    have h1 : q j = true := (List.mem_filter.1 (List.mem_of_getElem? h)).2
    exact ⟨h1, ((hJ.filter q).getElem?_inj (List.getElem?_eq_some_iff.1 h).1).1 (h.trans (h0 h1).symm)⟩
  · rintro ⟨h1, rfl⟩; exact h0 h1
end place

section slice
variable {S S' : Scene} {f : Spot → Option (Fl S)} {f' : Spot → Option (Fl S')} {k : ℕ} {N N' : ℕ}

/-- The piece number k is a slice of a ring with letters J. -/
structure Sliced (S : Scene) (f : Spot → Option (Fl S)) (k : ℕ) (w : Fin N → Bool) (δ : Fin N → Bool → TutteSide S.map) (β : Bool) (J : List (Fin N)) (R : ℕ) : Prop where
  loop : Loop S.map w δ β
  nodup : J.Nodup
  flag : ∀ n b, f (k,n,b) = fl (rl w δ J) n b
  slot : ∀ y n v, ¬ P2051.Slot S k y n v
  rims : ∀ y n v, (v,n) ∈ P2051.rim S k y ↔ ∃ c : Bool, y = (if c then 0 else 1) ∧ ∃ i, (J.filter fun i => w i = c)[n]? = some i ∧ v = lb (tutteNext S.map (δ i (!w i)))
  ports : ∀ n i, J[n]? = some i → n ≠ R → ∃ y p, (lb (tutteNext S.map (δ i (!w i))),p) ∈ P2051.port S k true y
  few : (Bad J).encard ≤ 5

variable {w : Fin N → Bool} {δ : Fin N → Bool → TutteSide S.map} {β : Bool} {J : List (Fin N)} {R : ℕ}
  {w' : Fin N' → Bool} {δ' : Fin N' → Bool → TutteSide S'.map} {J' : List (Fin N')} {R' : ℕ}

/-- The base at a letter. -/
theorem Loop.base (H : Loop S.map w δ β) {i b t} (h : δ i b = .inl t) : tutteNext S.map (δ i (!w i)) = bs S.map t := by
  obtain ⟨u, h1, h2, h3, -⟩ := H.tri i
  rw [h3]
  by_cases e : b = w i
  · subst e; rw [h1] at h; rw [Sum.inl_injective h]
  · have : b = !w i := by revert e; cases b <;> cases w i <;> simp
    subst this
    rw [h2] at h; rw [← Sum.inl_injective h, bs_seam]

theorem Loop.base_inj (H : Loop S.map w δ β) {i j} (h : lb (tutteNext S.map (δ i (!w i))) = lb (tutteNext S.map (δ j (!w j)))) : i = j := by
  obtain ⟨t, h1, h2, h3, -⟩ := H.tri i
  obtain ⟨u, g1, g2, g3, -⟩ := H.tri j
  have h := lb_inj h
  rw [h3, g3] at h
  rcases bs_eq.1 h with rfl | rfl
  · exact (H.inj _ _ _ _ (h1.trans g1.symm)).1
  · exact (H.inj _ _ _ _ (h2.trans g1.symm)).1

theorem slice_rim (H : Sliced S f k w δ β J R) {n b y p} : RimF S f (k,n,b) y p ↔ ∃ c : Bool, y = (if c then 0 else 1) ∧ (J.map w)[n]? = some c ∧ p = (((J.map w).take n).map fun a => decide (a = c)).count true := by
  unfold RimF
  constructor
  · rintro ⟨t, h1, h2⟩
    rw [H.flag] at h1
    obtain ⟨j, h3, h4⟩ := (fl_ring H.loop).1 h1
    obtain ⟨c, h5, i, h6, h7⟩ := (H.rims _ _ _).1 h2
    rw [lab, ← H.loop.base h4] at h7
    obtain rfl := H.loop.base_inj h7
    obtain ⟨h8, h9⟩ := (filter_place H.nodup h3).1 h6
    refine ⟨c, h5, by rw [List.getElem?_map, h3]; simpa using h8, ?_⟩
    rw [h9, ← List.map_take, ← List.map_take, List.map_map]; rfl
  · rintro ⟨c, h5, h6, h7⟩
    rw [List.getElem?_map] at h6
    obtain ⟨j, h3, h8⟩ := Option.map_eq_some_iff.1 h6
    obtain ⟨t, ht⟩ := H.loop.cross j (b != w j)
    refine ⟨t, by rw [H.flag]; exact (fl_ring H.loop).2 ⟨j, h3, ht⟩, (H.rims _ _ _).2 ⟨c, h5, j, (filter_place H.nodup h3).2 ⟨by simpa using h8, ?_⟩, by rw [lab, ← H.loop.base ht]⟩⟩
    rw [h7, ← List.map_take, ← List.map_take, List.map_map]; rfl

theorem slice_pair (H : Sliced S f k w δ β J R) (H' : Sliced S' f' k w' δ' β J' R') (hw : J.map w = J'.map w') : Pair (rl w δ J) (rl w' δ' J') :=
  pair_ring H.loop H'.loop (by simpa using congrArg List.length hw) H.nodup H'.nodup fun i j j' h1 h2 => by
    have := congrArg (fun l => l[i]?) hw
    simpa [h1, h2] using this

/-- The neighbour over the crossed side. -/
theorem slice_mate (H : Sliced S f k w δ β J R) (H' : Sliced S' f' k w' δ' β J' R') (hw : J.map w = J'.map w') {n b t t'} (h : fl (rl w δ J) n b = some t) (h' : fl (rl w' δ' J') n b = some t')
    (m : Mid J n) (m' : Mid J' n) : Tw (rl w δ J) (rl w' δ' J') (nb S.map t) (nb S'.map t') := by
  have same : ∀ (i : ℕ) j j', J[i]? = some j → J'[i]? = some j' → w j = w' j' := fun i j j' h1 h2 => by
    have := congrArg (fun l => l[i]?) hw
    simpa [h1, h2] using this
  obtain ⟨m, i, j, l, rfl, m1, m2, m3, rfl, rfl⟩ := m
  obtain ⟨m₀, i', j', l', e, m1', m2', m3', rfl, rfl⟩ := m'
  obtain rfl : m = m₀ := by omega
  obtain ⟨j, h1, h2⟩ := (fl_ring H.loop).1 h
  obtain rfl := Option.some.inj (m2.symm.trans h1)
  obtain ⟨j', h1', h2'⟩ := (fl_ring H'.loop).1 h'
  obtain rfl := Option.some.inj (m2'.symm.trans h1')
  have e0 := same _ _ _ m2 m2'
  cases hc : (b != w (cyclicNext i)) with
  | true =>
    have hc' : (b != w' (cyclicNext i')) = true := by rw [← e0]; exact hc
    rw [hc] at h2; rw [hc'] at h2'
    have k1 := H.loop.flip (cyclicNext i)
    have k1' := H'.loop.flip (cyclicNext i')
    rw [h2, flip_inl] at k1; rw [h2', flip_inl] at k1'
    refine ⟨m+2, false != w (cyclicNext (cyclicNext i)), (fl_ring H.loop).2 ⟨_, m3, by rw [k1]; simp⟩, (fl_ring H'.loop).2 ⟨_, m3', by rw [k1', same _ _ _ m3 m3']; simp⟩⟩
  | false =>
    have hc' : (b != w' (cyclicNext i')) = false := by rw [← e0]; exact hc
    rw [hc] at h2; rw [hc'] at h2'
    have k1 := H.loop.flip' (cyclicNext i)
    have k1' := H'.loop.flip' (cyclicNext i')
    rw [h2, flip_inl, P84.prev_next] at k1; rw [h2', flip_inl, P84.prev_next] at k1'
    refine ⟨m, true != w i, (fl_ring H.loop).2 ⟨_, m1, by rw [k1]; simp⟩, (fl_ring H'.loop).2 ⟨_, m1', by rw [k1', same _ _ _ m1 m1']; simp⟩⟩

theorem slice_to (H : Sliced S f k w δ β J R) (H' : Sliced S' f' k w' δ' β J' R') (hw : J.map w = J'.map w') {a c : Spot} (ha : a.1 = k) (hc : c.1 = k) {i : Fin 3}
    (hB : a.2.1 ∉ Bad J ∪ Bad J' ∪ {R}) (hi : ∀ t, f a = some t → i = side S t → ¬ OpF S f t ∧ ¬ OpF S f (opp S t)) : ToF S f a i c ↔ ToF S' f' a i c := by
  obtain ⟨k₀, n, b⟩ := a
  obtain ⟨k₁, l, e⟩ := c
  obtain rfl : k₀ = k := ha
  obtain rfl : k₁ = k₀ := hc
  have P := slice_pair H H' hw
  have hlen : J.length = J'.length := by simpa using congrArg List.length hw
  simp only [mem_union, mem_singleton_iff, not_or] at hB
  unfold ToF
  rw [H.flag, H'.flag, H.flag, H'.flag]
  have T (t t') (h : fl (rl w δ J) n b = some t) (h' : fl (rl w' δ' J') n b = some t') : fl (rl w δ J) l e = some (ST1.across S.map.1.val i t) ↔ fl (rl w' δ' J') l e = some (ST1.across S'.map.1.val i t') := by
    have T : Tw (rl w δ J) (rl w' δ' J') t t' := ⟨n, b, h, h'⟩
    refine list_to P T (fun u u' U => ?_) l e
    have hs := fits_side (P.fits T)
    obtain ⟨j, j1, j2⟩ := (fl_ring H.loop).1 h
    have hn : n < J.length := (List.getElem?_eq_some_iff.1 j1).1
    have hf : f (k₁,n,b) = some t := by rw [H.flag, h]
    by_cases h1 : i = side S t
    · obtain ⟨y, p, h2⟩ := H.ports n j j1 hB.2
      rw [H.loop.base j2] at h2
      exact ((hi t hf h1).1 ⟨(k₁,n,b), y, p, hf, t, hf, h2⟩).elim
    · by_cases h2 : i = 1
      · subst h2
        have m := slice_mate H H' hw h h' (by_contra fun h => hB.1.1 ⟨hn, h⟩) (by_contra fun h => hB.1.2 ⟨hlen ▸ hn, h⟩)
        exact ⟨fun e => by subst e; exact P.fun_right U m, fun e => by subst e; exact P.fun_left U m⟩
      · have e1 : ST1.across S.map.1.val i t = S03.seam S.map t := by
          unfold S03.seam; unfold side at h1
          split_ifs at h1 ⊢ <;> congr 1 <;> omega
        have e2 : ST1.across S'.map.1.val i t' = S03.seam S'.map t' := by
          rw [hs] at h1
          unfold S03.seam; unfold side at h1
          split_ifs at h1 ⊢ <;> congr 1 <;> omega
        rw [e1, e2]
        exact to_seam P T U
  constructor
  · rintro ⟨t, h1, h2⟩
    obtain ⟨t', h3, -⟩ := P.right h1
    exact ⟨t', h3, (T t t' h1 h3).1 h2⟩
  · rintro ⟨t', h1, h2⟩
    obtain ⟨t, h3, -⟩ := P.left h1
    exact ⟨t, h3, (T t t' h3 h1).2 h2⟩

/-- **Two slices with the same letters are the same picture**, with at most 22 exceptions. -/
theorem rigid_slice (H : Sliced S f k w δ β J R) (H' : Sliced S' f' k w' δ' β J' R') (hw : J.map w = J'.map w') : Rigid S S' f f' 22 k where
  shape := list_shape (slice_pair H H' hw) H.flag H'.flag
  same := list_same (slice_pair H H' hw) H.flag H'.flag
  rim n b y p := by rw [slice_rim H, slice_rim H', hw]
  slots y n := iff_of_false (fun ⟨v, h⟩ => H.slot _ _ _ h) fun ⟨v, h⟩ => H'.slot _ _ _ h
  back n b y m := iff_of_false (fun ⟨_, _, _, h⟩ => H.slot _ _ _ h) fun ⟨_, _, _, h⟩ => H'.slot _ _ _ h
  glue y n y' n' := iff_of_false (fun ⟨_, h, _⟩ => H.slot _ _ _ h) fun ⟨_, h, _⟩ => H'.slot _ _ _ h
  inner := by
    refine ⟨(fun n => (k,n,false)) '' (Bad J ∪ Bad J' ∪ {R}) ∪ (fun n => (k,n,true)) '' (Bad J ∪ Bad J' ∪ {R}), ?_, fun a ha ha' c hc i hi => ?_⟩
    · have h0 : (Bad J ∪ Bad J' ∪ {R}).encard ≤ 11 := by
        refine (encard_union_le _ _).trans ?_
        rw [encard_singleton]
        exact (add_le_add_left ((encard_union_le _ _).trans (add_le_add H.few H'.few)) 1).trans (by norm_num)
      refine (encard_union_le _ _).trans ((add_le_add ((encard_image_le _ _).trans h0) ((encard_image_le _ _).trans h0)).trans (by norm_num))
    · refine slice_to H H' hw ha' hc (fun h => ha ?_) hi
      obtain ⟨k₀, n, b⟩ := a
      obtain rfl : k₀ = k := ha'
      cases b
      · exact .inl ⟨n, h, rfl⟩
      · exact .inr ⟨n, h, rfl⟩
end slice
end CriticalFK.P2128
#print axioms CriticalFK.P2128.rigid_slice
