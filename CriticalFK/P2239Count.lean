import CriticalFK.P2239Names

/-! P2239: the lone labels are few (`lone_few`). At its deepest named disk n a lone label is on the last disk (`last_few`), or is used up at a step which is a piece of its own
(`jump_few`), or in a stretch of steps which belong to no piece (`gap_few`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2239
open I01 S03 P1856 P2051 P2129 P2133 P872 P873
open P865 (Adm isRing Occurs)

variable {x : PalmSample} {P : ℝ} {q : MosaicRequests} {m : MosaicMarks} {n : S12.Address} {M : ℕ}

/-- No disk at a named address has a tree run of length M. -/
def Thin (x : PalmSample) (q : MosaicRequests) (M : ℕ) : Prop := ∀ a ∈ names q, ∀ F, Arises x a F → F ∉ TreeRun M

abbrev frst (x : PalmSample) (P : ℝ) (q : MosaicRequests) (m : MosaicMarks) (i : ℕ) (r : MosaicRequest) : ℕ := (readMosaicPiece x P q m i r).first
abbrev lst (x : PalmSample) (P : ℝ) (q : MosaicRequests) (m : MosaicMarks) (i : ℕ) (r : MosaicRequest) : ℕ := (readMosaicPiece x P q m i r).last

/-- The step l of n belongs to no piece of n. -/
def Unc (x : PalmSample) (P : ℝ) (q : MosaicRequests) (m : MosaicMarks) (n : S12.Address) (l : ℕ) : Prop :=
  ∀ (i : ℕ) (r : MosaicRequest), q[i]? = some r → r.address = n → ((∃ a t u, r = .sweep a t u) → frst x P q m i r ≤ l → lst x P q m i r ≤ l) ∧
    ((∃ a t, r = .terminal a t) → l < frst x P q m i r) ∧ (r.isJump = true → frst x P q m i r ≠ l)

/-- The labels with a property. -/
abbrev labs (x : PalmSample) (Q : TutteSide (mp x) → Prop) : Set ℕ := {v | ∃ t, v = sideNumber (bs (mp x) t) ∧ Q (bs (mp x) t)}

theorem st_end {c : FanCaller (mp x)} (hc : mosaicCaller x n = some c) : ∃ z, mosaicState x n (mosaicTrace x n).length = some z := by
  rcases Nat.eq_zero_or_pos (mosaicTrace x n).length with h | h
  · rw [h]; exact ⟨_, P874.requestState_zero hc⟩
  · obtain ⟨l, hl⟩ : ∃ l, (mosaicTrace x n).length = l + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h).symm⟩
    obtain ⟨-, -, -, -, -, h⟩ := step_data hc (List.getElem?_eq_getElem (show l < (mosaicTrace x n).length by omega))
    exact ⟨_, by rw [hl]; exact h⟩

theorem rim_few {n' : ℕ+} {N : ST1.Decorated n'} {D : EmbeddedDisk N} (f : P1118.Fit D) (hM : 0 < M) (hT : D.filling ∉ TreeRun M) (h : ∀ t, .inl t ∉ range D.dart) :
    {v | ∃ t, v = sideNumber (bs N t) ∧ bs N t ∈ range D.dart}.encard ≤ (M : ℕ∞) := by
  have h1 : {v | ∃ t, v = sideNumber (bs N t) ∧ bs N t ∈ range D.dart} ⊆ (D.boundary.toFinset : Set ℕ) := by
    rintro _ ⟨t, rfl, ht⟩
    simpa using (bd_iff f.exact f.injective).2 ⟨ht, h t⟩
  refine (encard_le_encard h1).trans ?_
  rw [encard_coe_eq_coe_finsetCard]
  exact_mod_cast (List.toFinset_card_le _).trans (hollow f hM hT h).le

/-- **The last disk.** -/
theorem last_few (A : Adm x P q m) (hM : 0 < M) (hT : Thin x q M) (n : S12.Address) :
    (labs x fun d => Good x P q m n d ∧ d ∈ St x n (mosaicTrace x n).length).encard ≤ (M : ℕ∞) := by
  rcases eq_empty_or_nonempty (labs x fun d => Good x P q m n d ∧ d ∈ St x n (mosaicTrace x n).length) with h | ⟨_, t₀, -, G, h0⟩
  · rw [h]; simp
  obtain ⟨c, hc⟩ := G.caller
  obtain ⟨z, hz⟩ := st_end hc
  have hin : ∀ {d}, d ∈ St x n (mosaicTrace x n).length → d ∈ range z.disk.dart := by
    rintro d ⟨z', hz', h⟩; cases hz.symm.trans hz'; exact h
  refine (encard_le_encard ?_).trans (rim_few (P1118.state_fit hz) hM (hT n (names_mem G.name) _ (.inl ⟨_, z, hz, rfl⟩)) fun u hu => ?_)
  · rintro v ⟨t, rfl, -, h⟩; exact ⟨t, rfl, hin h⟩
  have hu' : .inl u ∈ St x n (mosaicTrace x n).length := ⟨z, hz, hu⟩
  have off : ∀ {l}, .inl u ∈ At x n l → False := fun {l} h => by
    obtain ⟨-, e, -, he, -⟩ := id h
    exact disjoint_left.1 (at_st hc (List.getElem?_eq_some_iff.1 he).1) h hu'
  rcases own A G.name hc G.mem G.lone (st_sub hc _ hu') with ⟨i, r, hi, hr, h, rfl⟩ | ⟨s, d', -, hd', h⟩
  · rcases hr with ⟨n, a, b, rfl⟩ | ⟨n, a, rfl⟩ | hr
    · obtain ⟨l, -, -, h⟩ := h; exact off h
    · obtain ⟨w, hw, -⟩ := h
      have h1 := P1374.state_length (by rw [hw]; rfl : (mosaicState x n _).isSome)
      exact G.lone i _ hi (.inr ⟨_, _, rfl⟩) ⟨w, hw, (state_anti hc h1 hw hz).2 (hin h0)⟩
    · obtain ⟨e, -, h, -⟩ := (ring_cons hr).1 h; exact off h
  · obtain ⟨l, e, -, -, h1, h2⟩ := P865.child_darts hd'
    exact off (h2 (h1 ▸ h))

/-- Two labels: the active slot and the other side of its edge. -/
theorem two_active (α : ℕ) : {v | ∃ t, v = sideNumber (bs (mp x) t) ∧ (sideNumber (bs (mp x) t) = α ∨ sideNumber (tutteFlip (mp x) (bs (mp x) t)) = α)}.encard ≤ 2 := by
  have h1 : {v | ∃ t, v = sideNumber (bs (mp x) t) ∧ sideNumber (tutteFlip (mp x) (bs (mp x) t)) = α}.encard ≤ 1 := by
    refine encard_le_one_iff.2 ?_
    rintro _ _ ⟨t, rfl, h⟩ ⟨t', rfl, h'⟩
    have h2 := P656.sideNumber_injective (h.trans h'.symm)
    rw [← P70.tutteFlip_involutive (mp x) (bs (mp x) t), h2, P70.tutteFlip_involutive]
  have h2 : {v | ∃ t, v = sideNumber (bs (mp x) t) ∧ (sideNumber (bs (mp x) t) = α ∨ sideNumber (tutteFlip (mp x) (bs (mp x) t)) = α)} ⊆
      {α} ∪ {v | ∃ t, v = sideNumber (bs (mp x) t) ∧ sideNumber (tutteFlip (mp x) (bs (mp x) t)) = α} := by
    rintro _ ⟨t, rfl, h | h⟩
    · exact .inl h
    · exact .inr ⟨t, rfl, h⟩
  refine (encard_le_encard h2).trans ((encard_union_le _ _).trans ?_)
  rw [encard_singleton]
  exact (add_le_add le_rfl h1).trans (by norm_num)

/-- **A step which is a piece of its own.** -/
theorem jump_few (A : Adm x P q m) (hM : 0 < M) (hT : Thin x q M) (n : S12.Address) (i : ℕ) :
    (labs x fun d => Good x P q m n d ∧ ∃ r, q[i]? = some r ∧ r.isJump = true ∧ r.address = n ∧ d ∈ At x n (frst x P q m i r)).encard ≤ ((M + 2 : ℕ) : ℕ∞) := by
  set V := labs x fun d => Good x P q m n d ∧ ∃ r, q[i]? = some r ∧ r.isJump = true ∧ r.address = n ∧ d ∈ At x n (frst x P q m i r) with hV
  rcases eq_empty_or_nonempty V with h | ⟨_, t₀, -, G₀, r, hi, hj, hn, h0⟩
  · rw [h]; simp
  obtain ⟨c, hc⟩ := G₀.caller
  obtain ⟨z, e, hz, he, -⟩ := id h0
  obtain ⟨z', hz', hv, hx, -, -⟩ := step_data hc he
  cases hz.symm.trans hz'
  have f := P1118.child_fit he
  have hsub : V ⊆ (V ∩ {v | ∃ t, v = sideNumber (bs (mp x) t) ∧ bs (mp x) t ∈ range e.child.dart}) ∪
      {v | ∃ t, v = sideNumber (bs (mp x) t) ∧ (sideNumber (bs (mp x) t) = z.frame.active ∨ sideNumber (tutteFlip (mp x) (bs (mp x) t)) = z.frame.active)} := by
    intro v hv'
    obtain ⟨t, rfl, G, r', hi', -, -, h⟩ := id hv'
    cases hi.symm.trans hi'
    by_cases h1 : bs (mp x) t ∈ range e.child.dart
    · exact .inl ⟨hv', t, rfl, h1⟩
    · obtain ⟨w, e', hw, he', h2, h3⟩ := h
      cases hz.symm.trans hw; cases he.symm.trans he'
      exact .inr ⟨t, rfl, lost_active hx hv h2 h1 h3⟩
  refine (encard_le_encard hsub).trans ((encard_union_le _ _).trans ?_)
  rw [Nat.cast_add]
  refine add_le_add ?_ (two_active _)
  rcases eq_empty_or_nonempty (V ∩ {v | ∃ t, v = sideNumber (bs (mp x) t) ∧ bs (mp x) t ∈ range e.child.dart}) with h | ⟨_, ⟨t, rfl, G, -⟩, t', ht, h1⟩
  · rw [h]; simp
  rw [← P656.sideNumber_injective ht] at h1
  refine (encard_le_encard inter_subset_right).trans (rim_few f hM (hT n (names_mem G.name) _ (.inr ⟨e, List.mem_of_getElem? he, rfl⟩)) fun u hu => ?_)
  -- a triangle in the child has an owner
  have hu' := child_at hc he hu
  rcases own A G.name hc G.mem G.lone (st_sub hc _ (at_sub _ hu')) with ⟨i', r', hi', hr', h, rfl⟩ | ⟨s, d', ho, hd', h⟩
  · exact (same_step A hi' hr' h hu' (child_at hc he h1) G.lone).2.2 e he hu
  · obtain ⟨l, e', he', -, h2, h3⟩ := P865.child_darts hd'
    obtain rfl : l = frst x P q m i r := by by_contra hl; exact disjoint_left.1 (at_disj hc hl) (h3 (h2 ▸ h)) hu'
    cases he.symm.trans he'
    exact G.deep _ (mem_kids ho hd') (h2 ▸ h1)

/-- **A stretch of steps which belong to no piece.** -/
theorem gap_few (A : Adm x P q m) (hM : 0 < M) (hT : Thin x q M) (n : S12.Address) (a : ℕ) :
    (labs x fun d => Good x P q m n d ∧ ∃ l, a ≤ l ∧ (∀ l', a ≤ l' → l' ≤ l → Unc x P q m n l') ∧ d ∈ At x n l).encard ≤ ((((names q).length + 5) * M : ℕ) : ℕ∞) := by
  rcases eq_empty_or_nonempty (labs x fun d => Good x P q m n d ∧ ∃ l, a ≤ l ∧ (∀ l', a ≤ l' → l' ≤ l → Unc x P q m n l') ∧ d ∈ At x n l) with h | ⟨_, t₀, -, G, l₀, a1, a2, a3⟩
  · rw [h]; simp
  obtain ⟨c, hc⟩ := G.caller
  set L := (mosaicTrace x n).length with hL
  let p : ℕ → Prop := fun T => ∀ l', a ≤ l' → l' < T → Unc x P q m n l'
  set T := Nat.findGreatest p L with hTd
  have reach : ∀ {l d}, a ≤ l → (∀ l', a ≤ l' → l' ≤ l → Unc x P q m n l') → d ∈ At x n l → l < T := fun {l d} _ h2 h3 => by
    obtain ⟨-, e, -, he, -⟩ := h3
    exact Nat.le_findGreatest (P := p) (List.getElem?_eq_some_iff.1 he).1 fun l' g1 g2 => h2 l' g1 (Nat.lt_succ_iff.1 g2)
  have hp : p T := Nat.findGreatest_spec (P := p) (Nat.zero_le L) fun l' _ h => absurd h (Nat.not_lt_zero _)
  have I : Idle x n (kidsOf x q n) a T := by
    refine ⟨a1.trans_lt (reach a1 a2 a3), Nat.findGreatest_le _, fun b hb => (Finset.mem_filter.1 hb).2.2, fun l h1 h2 u hu => ?_⟩
    rcases own A G.name hc G.mem G.lone (st_sub hc _ (at_sub _ hu)) with ⟨i, r, hi, hr, h, rfl⟩ | ⟨s, d', ho, hd', h⟩
    · exfalso
      obtain ⟨g1, g2, g3⟩ := hp l h1 h2 i r hi rfl
      rcases hr with ⟨n, t, v, rfl⟩ | ⟨n, t, rfl⟩ | hr
      · obtain ⟨l', h3, h4, h5⟩ := h
        obtain rfl : l' = l := by by_contra hl; exact disjoint_left.1 (at_disj hc hl) h5 hu
        exact absurd (g1 ⟨_, _, _, rfl⟩ h3) (not_le.2 h4)
      · exact disjoint_left.1 (at_st hc (g2 ⟨_, _, rfl⟩)) hu h
      · obtain ⟨e, -, h3, -⟩ := (ring_cons hr).1 h
        exact disjoint_left.1 (at_disj hc (g3 (P865.ring_jump hr).1)) h3 hu
    · exact ⟨_, mem_kids ho hd', h⟩
  refine (encard_le_encard ?_).trans ((I.count hc hM fun z hz => hT n (names_mem G.name) _ (.inl ⟨a, z, hz, rfl⟩)).trans ?_)
  · rintro v ⟨t, rfl, G', l, h1, h2, h3⟩
    exact ⟨t, rfl, ⟨l, h1, reach h1 h2 h3, h3⟩, G'.deep⟩
  · exact_mod_cast Nat.mul_le_mul_right M (Nat.add_le_add_right kids_card 5)

/-- Where a stretch begins: at the end of a piece or at the start. -/
def begins (x : PalmSample) (P : ℝ) (q : MosaicRequests) (m : MosaicMarks) (j : ℕ) : ℕ := (q[j]?.map fun r => lst x P q m j r).getD 0

/-- **Where a lone label is used up.** -/
theorem cases_of (A : Adm x P q m) {d} (G : Good x P q m n d) : d ∈ St x n (mosaicTrace x n).length ∨
    (∃ i < q.length, ∃ r, q[i]? = some r ∧ r.isJump = true ∧ r.address = n ∧ d ∈ At x n (frst x P q m i r)) ∨
      ∃ j < q.length + 1, ∃ l, begins x P q m j ≤ l ∧ (∀ l', begins x P q m j ≤ l' → l' ≤ l → Unc x P q m n l') ∧ d ∈ At x n l := by
  obtain ⟨c, hc⟩ := G.caller
  by_cases h1 : d ∈ St x n (mosaicTrace x n).length
  · exact .inl h1
  right
  obtain ⟨l, -, h2, h3⟩ := (between_iff hc (Nat.zero_le _) le_rfl).2 ⟨⟨_, P874.requestState_zero hc, by have := G.mem; rwa [P865.nameDarts_eq hc] at this⟩, h1⟩
  by_cases hj : ∃ i r, q[i]? = some r ∧ r.isJump = true ∧ r.address = n ∧ frst x P q m i r = l
  · obtain ⟨i, r, h4, h5, h6, rfl⟩ := hj
    exact .inl ⟨i, (List.getElem?_eq_some_iff.1 h4).1, r, h4, h5, h6, h3⟩
  right
  have hU : Unc x P q m n l := by
    intro i r hi hn
    refine ⟨fun hs h4 => ?_, fun ht => ?_, fun hj' h => hj ⟨i, r, hi, hj', hn, h⟩⟩
    · by_contra h5
      refine G.lone i r hi (.inl hs) ?_
      obtain ⟨a, t, u, rfl⟩ := hs
      cases hn; exact ⟨l, h4, not_le.1 h5, h3⟩
    · by_contra h5
      refine G.lone i r hi (.inr ht) ?_
      obtain ⟨a, t, rfl⟩ := ht
      cases hn
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (A.valid i _ hi).2.2.1
      obtain ⟨w, hw, h6⟩ := at_sub _ h3
      exact ⟨z, hz, (state_anti hc (not_lt.1 h5) hz hw).2 h6⟩
  -- the last end of a piece before l
  let J := (Finset.range (q.length + 1)).filter fun j => begins x P q m j ≤ l
  have hJ : J.Nonempty := ⟨q.length, Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_self _), by simp [begins]⟩⟩
  obtain ⟨j, hjJ, hmax⟩ := J.exists_max_image (begins x P q m) hJ
  obtain ⟨g1, g2⟩ := Finset.mem_filter.1 hjJ
  refine ⟨j, Finset.mem_range.1 g1, l, g2, fun l' h4 h5 i r hi hn => ?_, h3⟩
  have e : begins x P q m i = lst x P q m i r := by simp [begins, hi]
  have hle : lst x P q m i r ≤ l → lst x P q m i r ≤ l' := fun h =>
    ((e ▸ hmax i (Finset.mem_filter.2 ⟨Finset.mem_range.2 ((List.getElem?_eq_some_iff.1 hi).1.trans (Nat.lt_succ_self _)), by rw [e]; exact h⟩) : _)).trans h4
  obtain ⟨u1, u2, u3⟩ := hU i r hi hn
  refine ⟨fun hs h6 => hle (u1 hs (h6.trans h5)), fun ht => h5.trans_lt (u2 ht), fun hj' h6 => ?_⟩
  have h7 : lst x P q m i r = frst x P q m i r + 1 := by
    obtain ⟨-, -, -, -, h, -⟩ := P872.jump_read (r := r) (hn ▸ hc : mosaicCaller x r.address = some c) hj' rfl (A.valid i r hi); exact h
  rcases h5.lt_or_eq with h8 | h8
  · have := hle (by omega); omega
  · exact u3 hj' (h6.trans h8)

/-- The number for a list of requests. -/
def bound (q : MosaicRequests) : ℕ := (names q).length * (1 + q.length * 3 + (q.length + 1) * ((names q).length + 5))

/-- A union over a finite set of indices. -/
theorem union_few {ι : Type*} (F : Finset ι) (f : ι → Set ℕ) (k : ℕ) (h : ∀ i ∈ F, (f i).encard ≤ (k : ℕ∞)) : (⋃ i ∈ F, f i).encard ≤ ((F.card * k : ℕ) : ℕ∞) := by
  induction F using Finset.induction_on with
  | empty => simp
  | insert i F hi ih =>
    rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem hi, Nat.succ_mul, Nat.add_comm, Nat.cast_add]
    exact (encard_union_le _ _).trans (add_le_add (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

/-- **The lone labels are few.** -/
theorem lone_few (A : Adm x P q m) (hM : 0 < M) (hT : Thin x q M) : (labs x fun d => d ∈ Roots x ∧ Lone x P q m d).encard ≤ ((bound q * M : ℕ) : ℕ∞) := by
  let f : S12.Address → Set ℕ := fun n => labs x fun d => Good x P q m n d
  have h1 : (labs x fun d => d ∈ Roots x ∧ Lone x P q m d) ⊆ ⋃ n ∈ (names q).toFinset, f n := by
    rintro v ⟨t, rfl, h1, h2⟩
    obtain ⟨n, hn, G⟩ := deepest h1 h2
    exact mem_iUnion₂.2 ⟨n, List.mem_toFinset.2 hn, t, rfl, G⟩
  have h2 : ∀ n, (f n).encard ≤ (((1 + q.length * 3 + (q.length + 1) * ((names q).length + 5)) * M : ℕ) : ℕ∞) := fun n => by
    have h3 : f n ⊆ ((labs x fun d => Good x P q m n d ∧ d ∈ St x n (mosaicTrace x n).length) ∪
        ⋃ i ∈ Finset.range q.length, labs x fun d => Good x P q m n d ∧ ∃ r, q[i]? = some r ∧ r.isJump = true ∧ r.address = n ∧ d ∈ At x n (frst x P q m i r)) ∪
        ⋃ j ∈ Finset.range (q.length + 1), labs x fun d => Good x P q m n d ∧ ∃ l, begins x P q m j ≤ l ∧
          (∀ l', begins x P q m j ≤ l' → l' ≤ l → Unc x P q m n l') ∧ d ∈ At x n l := by
      rintro v ⟨t, rfl, G⟩
      rcases cases_of A G with h | ⟨i, hi, h⟩ | ⟨j, hj, h⟩
      · exact .inl (.inl ⟨t, rfl, G, h⟩)
      · exact .inl (.inr (mem_iUnion₂.2 ⟨i, Finset.mem_range.2 hi, t, rfl, G, h⟩))
      · exact .inr (mem_iUnion₂.2 ⟨j, Finset.mem_range.2 hj, t, rfl, G, h⟩)
    have h4 := union_few (Finset.range q.length) _ (M + 2) fun i _ => jump_few A hM hT n i
    have h5 := union_few (Finset.range (q.length + 1)) _ (((names q).length + 5) * M) fun j _ => gap_few A hM hT n (begins x P q m j)
    rw [Finset.card_range] at h4 h5
    refine (encard_le_encard h3).trans ((encard_union_le _ _).trans ((add_le_add ((encard_union_le _ _).trans (add_le_add (last_few A hM hT n) h4)) h5).trans ?_))
    have h6 : q.length * (M + 2) ≤ q.length * (3 * M) := Nat.mul_le_mul_left _ (by omega)
    have h7 : M + q.length * (M + 2) + (q.length + 1) * (((names q).length + 5) * M) ≤ (1 + q.length * 3 + (q.length + 1) * ((names q).length + 5)) * M := by
      calc _ ≤ M + q.length * (3 * M) + (q.length + 1) * (((names q).length + 5) * M) := by omega
        _ = _ := by ring
    exact_mod_cast h7
  refine (encard_le_encard h1).trans ((union_few _ f _ fun n _ => h2 n).trans ?_)
  have h8 := Nat.mul_le_mul_right ((1 + q.length * 3 + (q.length + 1) * ((names q).length + 5)) * M) (List.toFinset_card_le (names q))
  exact_mod_cast h8.trans (by unfold bound; rw [Nat.mul_assoc])
end CriticalFK.P2239
