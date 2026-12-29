import CriticalFK.K16Table

/-! K16: sides and births of the pieces, and the result: **a normal code has at most one table of links**, and blocks of two codes have the same wiring as soon as
one realization of each shows the same links and the interfaces have the same ends (`wiring_of_sample`). -/
noncomputable section
open Set MeasureTheory Filter
open scoped Classical
namespace CriticalFK.K16
open I01 I01.Wiring P872 P873 P865 P1629 P1800
open P866 (jumpEvent Known)

variable {c : FiniteChartCode} {x x' : PalmSample} {P P' : ℝ} {m m' : MosaicMarks}

/-- The one event of a designated jump. -/
theorem jump_one (hx : c.Realized x P m) {i r} (hi : (P865.reqs c)[i]? = some r) (hr : r.isJump = true) :
    ∃ e, (readMosaicPiece x P (P865.reqs c) m i r).events = [e] ∧ jumpEvent c x P m i = some e := by
  obtain ⟨z, e, h1, h2, -, h4⟩ := jump_before hi hr ((adm_of hx.1).valid i r hi)
  obtain ⟨_, e', h5, -, h6⟩ := jump_event hx hi hr
  rw [P865.firstAt_eq hi] at h6
  cases h2.symm.trans h6
  exact ⟨e, h4, h5⟩

theorem right_same (H : Normal c) (hL : Large c) (hx : c.Realized x P m) (hx' : c.Realized x' P' m') {i r} (hi : (P865.reqs c)[i]? = some r)
    (h : FoundRight (readMosaicPiece x P (P865.reqs c) m i r)) : FoundRight (readMosaicPiece x' P' (P865.reqs c) m' i r) := by
  unfold FoundRight at h ⊢
  rw [P865.request_eq] at h ⊢
  have key : r.isJump = true → (∃ e ∈ (readMosaicPiece x P (P865.reqs c) m i r).events, e.step.side = .right) →
      ∃ e ∈ (readMosaicPiece x' P' (P865.reqs c) m' i r).events, e.step.side = .right := by
    rintro hr ⟨e, he, hs⟩
    obtain ⟨e1, h1, h2⟩ := jump_one hx hi hr
    obtain ⟨e2, h3, h4⟩ := jump_one hx' hi hr
    rw [h1, List.mem_singleton] at he
    subst he
    have := side_of H hL hx hx' hi hr
    rw [h2, h4] at this
    refine ⟨e2, by rw [h3]; exact List.mem_singleton_self _, ?_⟩
    rw [← hs]
    exact (Option.some.inj this).symm
  cases r <;> first | exact h.elim | exact key rfl h

/-! ### Births -/

/-- Only one step of all callers cuts off the disk of a named child (`P1800.born_iff` for any step of the trace). -/
theorem birth_step (hx : c.Realized x P m) {n : S12.Address} {s i0 : ℕ} {t0} (h0 : (P865.reqs c)[i0]? = some (.terminal (child n s) t0))
    (hn : ∃ (i1 : ℕ) (t1 : MosaicTime), (P865.reqs c)[i1]? = some (.terminal n t1)) {l : ℕ} {d} {e0 : PeelEvent (ST1.representative x.2.1.1.1)} (hd : mosaicCaller x (child n s) = some d)
    (he0 : (mosaicTrace x n)[l]? = some e0) (hde : d.disk = e0.child) {n' : S12.Address} {l' : ℕ} {e1 : PeelEvent (ST1.representative x.2.1.1.1)} (or : Occurs (P865.reqs c) n') (h3 : (mosaicTrace x n')[l']? = some e1)
    (hk : d.disk.key = e1.child.key) : n' = n ∧ l' = l := by
  have A : Adm x P (P865.reqs c) m := adm_of hx.1
  obtain ⟨d1, hd1, hpos⟩ := live_of A h0
  cases hd.symm.trans hd1
  obtain ⟨y, hy, hy1⟩ := key_dart hd hpos hk
  obtain ⟨i1, t1, h4⟩ := hn
  obtain ⟨cn, hcn, -⟩ := A.darts h4
  obtain ⟨cr, hcr⟩ := P1118.caller_of_trace h3
  have oa : Occurs (P865.reqs c) (child n s) := occurs_terminal h0 .refl
  have on : Occurs (P865.reqs c) n := occurs_terminal h4 .refl
  have yl : y ∈ At x n l := child_at hcn he0 (by rwa [nameDarts_eq hd, hde] at hy)
  have yr : y ∈ At x n' l' := child_at hcr h3 hy1
  have yr' := st_sub hcr _ (at_sub _ yr)
  have same : ∀ {b l l'}, (∃ cb, mosaicCaller x b = some cb) → y ∈ At x b l → y ∈ At x b l' → l = l' := fun ⟨cb, hb⟩ h1 h2 => by
    by_contra hne
    exact Set.disjoint_left.1 (at_disj hb hne) h1 h2
  rcases nest A.unique on or hcn hcr with hu | hu | hu
  · rcases hu.cases_head with e | ⟨b, ⟨s', rfl⟩, hb⟩
    · subst e
      exact ⟨rfl, same ⟨_, hcr⟩ yr yl⟩
    · exfalso
      obtain ⟨d2, hd2, hs2⟩ := under_some hb hcr
      by_cases hss : s = s'
      · subst hss; exact not_above hd hb h3 hk
      · exact Set.disjoint_left.1 (child_apart A.unique hss oa (Occurs.up hb or) hd hd2) hy (hs2 yr')
  · rcases hu.cases_head with e | ⟨b, ⟨s', rfl⟩, hb⟩
    · obtain rfl := e
      exact ⟨rfl, same ⟨_, hcr⟩ yr yl⟩
    · exfalso
      obtain ⟨d2, hd2, hs2⟩ := under_some hb hcn
      obtain ⟨l', e', he', hde', hn', ha'⟩ := child_darts hd2
      have := same ⟨_, hcr⟩ yr (ha' (hn' ▸ hs2 (st_sub hcn _ (at_sub _ yl))))
      subst this
      cases h3.symm.trans he'
      have h5 := A.unique _ _ (Occurs.up hb on) oa _ _ hd2 hd (by rw [hde', hk])
      have h6 := (Under.length hb).1
      rw [h5, child_length] at h6
      omega
  · exact absurd yr' (Set.disjoint_left.1 hu (st_sub hcn _ (at_sub _ yl)))

/-- A root is not cut off by any step (`P1800.root_born` for any step of the trace). -/
theorem root_step {a : S12.Address} (ha : a = [] ∨ a = [0]) {d} (hd : mosaicCaller x a = some d) (hpos : 0 < d.disk.filling.1) {n : S12.Address} {l : ℕ} {e1 : PeelEvent (ST1.representative x.2.1.1.1)}
    (h3 : (mosaicTrace x n)[l]? = some e1) : d.disk.key ≠ e1.child.key := by
  intro hk
  obtain ⟨cr, hcr⟩ := P1118.caller_of_trace h3
  obtain ⟨y, hy, hy1⟩ := key_dart hd hpos hk
  have yr := st_sub hcr _ (at_sub _ (child_at hcr h3 hy1))
  obtain ⟨pair, hp⟩ := cut_of hd
  have hroot : Disjoint (nameDarts x []) (nameDarts x [0]) := by
    rw [(root_darts hp).1, (root_darts hp).2]; exact (P874.central_split x hp).1
  rcases under_root n with h | h <;> rcases ha with rfl | rfl
  · exact not_above hd h h3 hk
  · exact Set.disjoint_left.1 hroot ((under_some h hcr).choose_spec.2 yr) hy
  · exact Set.disjoint_left.1 hroot hy ((under_some h hcr).choose_spec.2 yr)
  · exact not_above hd h h3 hk

/-- **No sweep cuts off the disk of a caller of the code**: this is done by a designated jump, and a sweep contains none. -/
theorem sweep_none (H : Normal c) (hx : c.Realized x P m) {i n t u} (hi : (P865.reqs c)[i]? = some (.sweep n t u)) {a} (ha : Known c a) {d}
    (hd : mosaicCaller x a = some d) {e} (he : e ∈ (readMosaicPiece x P (P865.reqs c) m i (.sweep n t u)).events) : d.disk.key ≠ e.child.key := by
  have A : Adm x P (P865.reqs c) m := adm_of hx.1
  have term : ∀ {a}, Occurs (P865.reqs c) a → ∃ (i1 : ℕ) (t1 : MosaicTime), (P865.reqs c)[i1]? = some (.terminal a t1) := fun ha => by
    obtain ⟨_, _, i, t, h, -⟩ := H.chains _ ha
    exact ⟨i, t, h⟩
  -- the place of the event in the trace
  obtain ⟨l, h1, h2, h3⟩ : ∃ l, (readMosaicPiece x P (P865.reqs c) m i (.sweep n t u)).first ≤ l ∧
      l < (readMosaicPiece x P (P865.reqs c) m i (.sweep n t u)).last ∧ (mosaicTrace x n)[l]? = some e := by
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 he
    change (((mosaicTrace x n).drop (requestStep x P (P865.reqs c) m n t)).take (requestStep x P (P865.reqs c) m n u - requestStep x P (P865.reqs c) m n t))[k]? = some e at hk
    rw [List.getElem?_take] at hk
    split_ifs at hk with hlt
    rw [List.getElem?_drop] at hk
    refine ⟨_, Nat.le_add_right _ k, ?_, hk⟩
    change requestStep x P (P865.reqs c) m n t + k < requestStep x P (P865.reqs c) m n u
    omega
  have root : (a = [] ∨ a = [0]) → d.disk.key ≠ e.child.key := fun h0 => by
    have : ∃ d, mosaicCaller x a = some d ∧ 0 < d.disk.filling.1 := by
      rcases known_cases ha with rfl | h1
      · exact blue_live H.form hx
      · obtain ⟨i1, t1, h2⟩ := term h1
        exact live_of A h2
    obtain ⟨d', hd', hpos⟩ := this
    cases hd.symm.trans hd'
    exact root_step h0 hd hpos h3
  rcases child_cases a with h | h | ⟨n', s, rfl⟩
  · exact root (.inl h)
  · exact root (.inr h)
  intro hk
  have oa := (known_cases ha).resolve_left fun h => by have := congrArg List.length h; rw [child_length] at this; cases this
  obtain ⟨i0, t0, h0⟩ := term oa
  have hn := term (Occurs.up (.single ⟨s, rfl⟩) oa)
  obtain ⟨j, rj, g1, g2, g3, g4⟩ := birth_place H h0 ⟨x, P, m, hx⟩
  obtain ⟨d0, e0, k1, k2, k3⟩ := g4 x P m hx
  cases hd.symm.trans k1
  obtain ⟨rfl, rfl⟩ := birth_step hx h0 hn hd k2 k3 (occurs_moves hi (moves_central rfl)) h3 hk
  -- the sweep and the designated jump exclude each other
  rw [P865.firstAt_eq g1] at h1 h2
  have hl := (P1514.jump_first g2 g1 (A.valid j rj g1)).2
  have hne : i ≠ j := by rintro rfl; cases hi.symm.trans g1; cases g2
  have hs := A.separate i _ j rj hi g1 hne
  unfold MosaicPiece.Separate at hs
  rw [P865.request_eq, P865.request_eq] at hs
  cases rj <;> simp only [MosaicRequest.isJump, Bool.false_eq_true] at g2 <;>
    simp only [MosaicRequest.address] at g3 <;> subst g3 <;>
    simp only [MosaicRequest.address, MosaicRequest.isJump, forall_const, Bool.false_eq_true, false_and, or_false] at hs <;> omega

theorem born_same (H : Normal c) (hx : c.Realized x P m) (hx' : c.Realized x' P' m') {i j r s} (hi : (P865.reqs c)[i]? = some r)
    (hj : (P865.reqs c)[j]? = some s) (h : Born (readMosaicPiece x P (P865.reqs c) m i r) (readMosaicPiece x P (P865.reqs c) m j s)) :
    Born (readMosaicPiece x' P' (P865.reqs c) m' i r) (readMosaicPiece x' P' (P865.reqs c) m' j s) := by
  have ha : Known c s.address := ⟨s, List.mem_of_getElem? hj, List.prefix_rfl⟩
  obtain ⟨e, he, d, hd, hk⟩ := h
  rw [P865.request_eq] at hd
  by_cases hr : r.isJump = true
  · obtain ⟨e1, h1, h2⟩ := jump_one hx hi hr
    rw [h1, List.mem_singleton] at he
    subst he
    obtain ⟨e2, d2, k1, k2, k3⟩ := (born_of H hx hx' hi hr ha).1 ⟨e, d, h2, hd, hk⟩
    obtain ⟨e3, h3, h4⟩ := jump_one hx' hi hr
    cases k1.symm.trans h4
    exact ⟨e2, by rw [h3]; exact List.mem_singleton_self _, d2, by rw [P865.request_eq]; exact k2, k3⟩
  · exfalso
    cases r with
    | sweep n t u => exact sweep_none H hx hi ha hd he hk
    | bridge => exact hr rfl
    | face => exact hr rfl
    | chunk => exact hr rfl
    | _ => cases he

/-! ### The table -/

/-- **The links between two pieces are the same at all realizations of a normal code.** -/
theorem linkAt_same (H : Normal c) (hL : Large c) (hx : c.Realized x P m) (hx' : c.Realized x' P' m') (i j : ℕ) : linkAt c x P m i j = linkAt c x' P' m' i j := by
  unfold linkAt
  have get : ∀ (x : PalmSample) (P : ℝ) (m : MosaicMarks) (k : ℕ), (finiteMosaicPieces x P c.key.requests m)[k]? =
      ((P865.reqs c)[k]?).map (readMosaicPiece x P (P865.reqs c) m k) := fun x P m k => P865.pieces_get x P c.key.requests m k
  rw [get, get, get, get]
  cases hi : (P865.reqs c)[i]? with
  | none => rfl
  | some r =>
    cases hj : (P865.reqs c)[j]? with
    | none => rfl
    | some s =>
      refine Prod.ext (decide_eq_decide.2 ?_) (Prod.ext (decide_eq_decide.2 ?_) (Prod.ext (decide_eq_decide.2 ?_) (decide_eq_decide.2 ?_)))
      · exact ⟨right_same H hL hx hx' hi,right_same H hL hx' hx hi⟩
      · exact ⟨older_same H.form hx hx' hi hj,older_same H.form hx' hx hi hj⟩
      · exact ⟨joined_same H.form hx hx' hi hj,joined_same H.form hx' hx hi hj⟩
      · exact ⟨born_same H hx hx' hi hj,born_same H hx' hx hi hj⟩

/-- The table of the block b at one sample. -/
def tableAt (q : LocalChartType) (x : PalmSample) (P : ℝ) (m : MosaicMarks) : List (List (Bool × Bool × Bool × Bool)) :=
  (q.1.groups.getD q.2.val []).map fun i => (q.1.groups.getD q.2.val []).map fun j => linkAt q.1 x P m i j

/-- **A normal code has one table**, the one of any of its realizations. -/
theorem table_one {q : LocalChartType} (H : Normal q.1) (hL : Large q.1) (hx : q.1.Realized x P m) : tables q = {tableAt q x P m} := by
  ext M
  constructor
  · rintro ⟨x',P',m',hx',rfl⟩
    change _ = tableAt q x P m
    unfold tableAt
    simp only [linkAt_same H hL hx' hx]
  · rintro rfl
    exact ⟨x,P,m,hx,rfl⟩

/-- **The supply of shared charts**: two blocks have the same wiring if ONE realization of each shows the same table, and the ends of the interfaces agree. -/
theorem wiring_of_sample {q q' : LocalChartType} (H : Normal q.1) (hL : Large q.1) (H' : Normal q'.1) (hL' : Large q'.1) (hx : q.1.Realized x P m)
    (hx' : q'.1.Realized x' P' m') (ht : tableAt q x P m = tableAt q' x' P' m')
    (he : ((q.1.groups.getD q.2.val []).map fun i => (q.1.groups.getD q.2.val []).map fun j => ends q.1 i j) =
      (q'.1.groups.getD q'.2.val []).map fun i => (q'.1.groups.getD q'.2.val []).map fun j => ends q'.1 i j) : blockWiring q = blockWiring q' :=
  Prod.ext (by change tables q = tables q'; rw [table_one H hL hx, table_one H' hL' hx', ht]) he

/-- What equal wirings say at two samples (the direction which a reader needs). -/
theorem table_of_wiring {q q' : LocalChartType} (H : Normal q.1) (hL : Large q.1) (H' : Normal q'.1) (hL' : Large q'.1) (hx : q.1.Realized x P m)
    (hx' : q'.1.Realized x' P' m') (h : blockWiring q = blockWiring q') : tableAt q x P m = tableAt q' x' P' m' := by
  have h1 : tables q = tables q' := congrArg Prod.fst h
  rw [table_one H hL hx, table_one H' hL' hx'] at h1
  exact singleton_injective h1

end CriticalFK.K16
#print axioms CriticalFK.K16.wiring_of_sample
#print axioms CriticalFK.K16.table_of_wiring
