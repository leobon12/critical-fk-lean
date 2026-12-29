import CriticalFK.P865Labels

/-! P865: a child whose terminal is in the schedule is born at a designated step of its parent. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P865
open I01 S03 P873 P872

variable {x : PalmSample} {P : ℝ} {m : MosaicMarks} {q : MosaicRequests}

/-- Name, rank, step and event of a child. -/
theorem child_data {n : S12.Address} {s : ℕ} {d} (h : mosaicCaller x (child n s) = some d) :
    ∃ (f : Bool) (κ : ℚ) (r l : ℕ) (e : PeelEvent (ST1.representative x.2.1.1.1)),
      Encodable.decode (α := Bool × ℚ × ℕ) s = some (f, κ, r) ∧
      (mosaicJumpIndices x n (palmBlue x) κ f)[r]? = some l ∧ (mosaicTrace x n)[l]? = some e ∧
      d.disk = e.child ∧ (match e.step with | .bridge _ _ => f = false | .face _ _ => f = true) := by
  rw [mosaicCaller_child] at h
  obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.mp h
  have ht : callerTrace x.2.1 c = mosaicTrace x n := by rw [mosaicTrace, hc]; rfl
  unfold descendMosaicCaller at h
  obtain ⟨⟨f, κ, r⟩, h0, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split_ifs at h
  rw [ht] at h
  obtain ⟨j, hj, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  have hj' : (mosaicJumpIndices x n (palmBlue x) κ f)[r]? = some j := hj
  refine ⟨f, κ, r, j, e, h0, hj', he, P505.detachedCaller_disk _ _ _, ?_⟩
  have h4 := (List.mem_filter.mp (List.mem_of_getElem? hj')).2
  rw [he] at h4
  cases hs : e.step with
  | bridge s j => simp [hs] at h4; exact h4.1
  | face s runs => simp [hs] at h4; exact h4.1

theorem Adm.darts (A : Adm x P q m) {i a t} (hi : q[i]? = some (.terminal a t)) :
    ∃ c, mosaicCaller x a = some c ∧ ((readMosaicPiece x P q m i (.terminal a t)).ownedDarts).Nonempty ∧
      (readMosaicPiece x P q m i (.terminal a t)).ownedDarts ⊆ nameDarts x a := by
  obtain ⟨c, hc⟩ := caller_of (A.valid i _ hi) (by rintro ⟨_, _, h⟩; cases h)
  obtain ⟨z, hz, hp⟩ := A.alive i a t hi
  have hz' : mosaicState x a (readMosaicPiece x P q m i (.terminal a t)).first = some z := hz
  have ho : (readMosaicPiece x P q m i (.terminal a t)).ownedDarts = range z.disk.dart := by
    unfold MosaicPiece.ownedDarts; rw [request_eq]; simp only [hz]; rfl
  rw [ho]
  exact ⟨c, hc, ⟨_, P656.slotDart z.disk hp 0, rfl⟩, fun d hd => st_sub hc _ ⟨z, hz', hd⟩⟩

theorem child_ne (n : S12.Address) (s : ℕ) : child n s ≠ n := by
  intro h
  have := congrArg List.length h
  unfold child at this
  split at this <;> simp_all

/-- **The step of the birth is designated.** -/
theorem birth_step (A : Adm x P q m) {n : S12.Address} {s i : ℕ} {t : MosaicTime}
    (hi : q[i]? = some (MosaicRequest.terminal (child n s) t))
    {S J} (hS : Served q n S J) {l : ℕ} (hl : nameDarts x (child n s) ⊆ At x n l) :
    ∃ j ∈ J, firstAt x P m q j = l := by
  obtain ⟨i', t', hi', hch⟩ := hS
  obtain ⟨d, hd, ⟨y, hy⟩, hsub⟩ := A.darts hi
  obtain ⟨c, hc, -⟩ := A.darts hi'
  obtain ⟨-, h2, -⟩ := chain_ledger A.toFine hch
  have hT : (readMosaicPiece x P q m i' (.terminal n t')).first = requestStep x P q m n t' := rfl
  have hyl := hl (hsub hy)
  have hne : i ≠ i' := by
    rintro rfl
    have := Option.some.inj (hi.symm.trans hi')
    injection this with h; exact child_ne _ _ h
  rcases Nat.lt_or_ge l (requestStep x P q m n t') with h | h
  · rcases h2 l h with ⟨j, hj, u, v, hq, h3, h4⟩ | h3
    · exfalso
      have hv := A.valid j _ hq
      have hev : (readMosaicPiece x P q m j (.sweep n u v)).events =
        ((mosaicTrace x n).drop (readMosaicPiece x P q m j (.sweep n u v)).first).take
          ((readMosaicPiece x P q m j (.sweep n u v)).last - (readMosaicPiece x P q m j (.sweep n u v)).first) := rfl
      -- the darts of the child of step l
      obtain ⟨l', e', he', -, hn, ha⟩ := child_darts hd
      obtain rfl : l' = l := by
        by_contra hll
        exact Set.disjoint_left.mp (at_disj hc hll) (ha (hn ▸ hsub hy)) hyl
      refine Set.disjoint_left.mp (A.apart i _ j _ hi hq (by
        rintro rfl; have := Option.some.inj (hi.symm.trans hq); cases this)).1 hy ?_
      unfold MosaicPiece.ownedDarts
      rw [request_eq]
      refine ⟨e', ?_, hn ▸ hsub hy⟩
      rw [hev]
      refine List.mem_of_getElem? (i := l' - (readMosaicPiece x P q m j (.sweep n u v)).first) ?_
      rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.add_sub_cancel' h3]
      exact he'
    · exact h3
  · exfalso
    obtain ⟨z', hz', -⟩ := A.alive i' n t' hi'
    have hz2 : mosaicState x n (requestStep x P q m n t') = some z' := hz'
    obtain ⟨z, e, hz, he, hyz, -⟩ := hyl
    refine Set.disjoint_left.mp (A.apart i _ i' _ hi hi' hne).1 hy ?_
    unfold MosaicPiece.ownedDarts
    rw [request_eq]
    simp only [hz']
    exact (state_anti hc h hz2 hz).2 hyz

/-- Inner labels of a ring slice find the step of the child which consumes them. -/
theorem touch_step {h : ℕ} (A : Adm x P (mosaicRequests h) m) {n : S12.Address} {i r}
    (hi : (mosaicRequests h)[i]? = some r) (hr : isRing r = true) (hn : r.address = n) {s : ℕ}
    (ht : ∃ (i' : ℕ) (r' : MosaicRequest) (y : ℕ), (mosaicRequests h)[i']? = some r' ∧ ¬ IsCentral r' ∧
      Under (child n s) r'.address ∧ ∃ a b l, (l,a) ∈ chartInterface x P h m (i,true,1) ∧
      (l,b) ∈ chartInterface x P h m (i',false,y)) {l : ℕ} (hl : nameDarts x (child n s) ⊆ At x n l) :
    firstAt x P m (mosaicRequests h) i = l := by
  subst hn
  obtain ⟨i', r', y, hi', hc', hu, a, b, l0, h1, h2⟩ := ht
  obtain ⟨c, e, z, side, runs, hc, he, hz, -⟩ := ring_read hr (A.valid i r hi)
  obtain ⟨d1, hd1, k1⟩ := inner_label hi hr (A.valid i r hi) h1 he
  obtain ⟨d2, hd2, k2⟩ := outer_label A hi' hc' h2
  obtain rfl := P656.sideNumber_injective (k1.trans k2.symm)
  obtain ⟨c', hc''⟩ := caller_of (A.valid i' r' hi') hc'
  obtain ⟨_, -, hsub⟩ := under_some hu hc''
  rw [firstAt_eq hi]
  by_contra hne
  exact Set.disjoint_left.mp (at_disj hc hne) (child_at hc he hd1) (hl (hsub hd2))

end CriticalFK.P865
