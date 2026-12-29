import CriticalFK.P1514Sep

/-! P1514: in a stage with the order of an admissible stage the pieces have no dart and no triangle in common. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1514
open I01 S03 P873 P872 P865

variable {x y : PalmSample} {P P' : ℝ} {q : MosaicRequests} {m : MosaicMarks}

theorem swallow_child {n c} (hc : mosaicCaller x n = some c) {i r l} (hv : (readMosaicPiece x P q m i r).Valid P q m)
    (h : Covers x P m q i r n l) {e : PeelEvent (ST1.representative x.2.1.1.1)} (he : (mosaicTrace x n)[l]? = some e) :
    range e.child.dart ⊆ (readMosaicPiece x P q m i r).ownedDarts := (swallow hc hv h).1 e he

/-- The active side of the state before a bridge is a dart of the bridge piece. -/
theorem bridge_dart {i a ε} (hv : (readMosaicPiece x P q m i (.bridge a ε)).Valid P q m) :
    ∃ e z d, (mosaicTrace x a)[(readMosaicPiece x P q m i (.bridge a ε)).first]? = some e ∧
      mosaicState x a (readMosaicPiece x P q m i (.bridge a ε)).first = some z ∧
      (∀ side runs, e.step ≠ .face side runs) ∧
      d ∈ range z.disk.dart ∧ sideNumber d = z.frame.active ∧ d ∈ (readMosaicPiece x P q m i (.bridge a ε)).ownedDarts := by
  cases hj : mosaicJump x a P ε false (m.2[i]?.getD 0) with
  | none => simp [readMosaicPiece, MosaicRequest.address, hj, MosaicPiece.Valid] at hv
  | some je =>
    obtain ⟨l, h1, h⟩ := Option.bind_eq_some_iff.mp hj
    obtain ⟨e, h2, h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj h
    have h3 := (List.mem_filter.mp (List.mem_of_getElem? h1)).2
    rw [h2] at h3
    obtain ⟨c, hc⟩ := caller_of hv (by rintro ⟨_, _, h⟩; cases h)
    obtain ⟨z, hz, hpe, -, hsp, -⟩ := step_data hc h2
    have hd : ∃ d, sideNumber (z.disk.dart d) = z.frame.active := by
      obtain ⟨-, -, -, -, hpe⟩ := hpe
      rcases e with ⟨st, ins, C, E⟩
      cases st with
      | face s runs => simp at h3
      | bridge s j =>
        cases ins with
        | face => exact hpe.elim
        | bridge s' j' p => obtain ⟨-, -, -, -, d, hd, -⟩ := hpe; exact ⟨d, hd⟩
    obtain ⟨d, hd⟩ := hd
    have hn : z.disk.dart d ∉ range e.child.dart ∪ range e.after.disk.dart := fun h => hsp.slot _ h hd
    refine ⟨e, z, z.disk.dart d, ?_, ?_, fun side runs h => by simp [h] at h3, ⟨d, rfl⟩, hd, ?_⟩
    · simp only [readMosaicPiece, MosaicRequest.address, hj]; exact h2
    · simp only [readMosaicPiece, MosaicRequest.address, hj]; exact hz
    · simp only [readMosaicPiece, MosaicRequest.address, hj, MosaicPiece.ownedDarts]
      refine ⟨⟨z, hz, d, rfl⟩, fun e' he' => ?_⟩
      rw [List.mem_singleton.mp he']
      exact ⟨fun h => hn (.inl h), fun h => hn (.inr h)⟩

/-- **Every piece of a caller has a dart or a triangle.** -/
theorem witness (S : Sit x P q m) {j s} (hj : q[j]? = some s) (hs : ¬ IsCentral s) (hf : ∀ a, s ≠ .fresh a) :
    (∃ d ∈ (readMosaicPiece x P q m j s).ownedDarts, d ∈ nameDarts x s.address) ∨
    ∃ t, P874.flagRange x t ⊆ (readMosaicPiece x P q m j s).cell ∧ (.inl t) ∈ nameDarts x s.address := by
  have hv := S.valid j s hj
  obtain ⟨c, hc⟩ := caller_of hv hs
  have hn := named_of_occurs (occurs_of hj hs)
  have ring : isRing s = true → ∃ t, P874.flagRange x t ⊆ (readMosaicPiece x P q m j s).cell ∧
      (.inl t) ∈ nameDarts x s.address := by
    intro hr
    obtain ⟨-, e, z, side, runs, -, he, hz, -, -, hst, h1, h2, -⟩ := ring_read hr hv
    obtain ⟨-, -, k, -⟩ := ring_at hr hv he hz hst
    obtain ⟨z', hz', hpe, hx, -, -⟩ := step_data hc he
    obtain rfl := Option.some.inj (hz.symm.trans hz')
    obtain ⟨t, ht⟩ := ring_letter hpe hx hst (h1.trans_le h2)
    refine ⟨t, ht.trans ((slice_mono _ le_rfl (Nat.succ_le_of_lt h1)).trans k), ?_⟩
    refine st_sub hc _ (at_sub _ (exposed_at hc he hz ?_).1)
    unfold exposedOperation
    rw [hst]
    exact .inl (slice_outer hst _ _ (ht ⟨P874.centre, rfl⟩))
  cases s with
  | central t u => exact (hs ⟨t, u, rfl⟩).elim
  | fresh a => exact (hf a rfl).elim
  | bridge a ε =>
    obtain ⟨e, z, d, -, hz, -, hd, -, ho⟩ := bridge_dart hv
    exact .inl ⟨d, ho, st_sub hc _ ⟨z, hz, hd⟩⟩
  | face a ε => exact .inr (ring rfl)
  | chunk a ε t u => exact .inr (ring rfl)
  | sweep a u v =>
    have w : Works q a j (.sweep a u v) := ⟨hj, rfl, .inl rfl⟩
    obtain ⟨l, e, t, h1, he, ht, h2, -⟩ := S.flag a hn (.first j) ⟨_, w⟩
    have h3 := h2 (.last j) ⟨_, w⟩ (by
      simp only [val]; rw [firstAt_eq hj, lastAt_eq hj]; exact hv.2.2.2.2.2.1)
    exact .inl ⟨.inl t, swallow_child hc hv ⟨hj, .inl ⟨⟨u, v, rfl⟩, h1, h3⟩⟩ he ht, st_sub hc _ (at_sub _ (child_at hc he ht))⟩
  | terminal a u =>
    have w : Works q a j (.terminal a u) := ⟨hj, rfl, .inr (.inr ⟨u, rfl⟩)⟩
    obtain ⟨l, e, t, h1, he, ht, -⟩ := S.flag a hn (.first j) ⟨_, w⟩
    exact .inl ⟨.inl t, swallow_child hc hv ⟨hj, .inr ⟨⟨u, rfl⟩, h1⟩⟩ he ht, st_sub hc _ (at_sub _ (child_at hc he ht))⟩

theorem stuff_fresh (i : ℕ) (a : S12.Address) : stuff (readMosaicPiece x P q m i (.fresh a)) = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun d hd => ?_
  rcases stuff_cases hd with hd | ⟨t, -, ht⟩
  · exact hd.elim
  · exact ht.elim

theorem stuff_name {i r c} (hc : mosaicCaller x r.address = some c) (hi : q[i]? = some r)
    (hv : (readMosaicPiece x P q m i r).Valid P q m) (hr : ¬ IsCentral r) {d}
    (hd : d ∈ stuff (readMosaicPiece x P q m i r)) : d ∈ nameDarts x r.address := by
  rcases place hc hi hv rfl hr hd with ⟨l, -, h⟩ | ⟨-, h⟩ | ⟨-, e, -, h, -⟩
  · exact st_sub hc _ (at_sub _ h)
  · exact st_sub hc _ h
  · exact st_sub hc _ (at_sub _ h)

/-- No piece reaches into a disk which another piece works on: the piece `i` belongs to a caller above the caller of `j`. -/
theorem above (A : Adm x P q m) (Sx : Sit x P q m) (Sy : Sit y P' q m) (E : Same x P y P' q m) {i j r s}
    (hi : q[i]? = some r) (hj : q[j]? = some s) (hr : ¬ IsCentral r) (hs : ¬ IsCentral s) {b}
    (hu : Under (child r.address b) s.address) :
    Disjoint (stuff (readMosaicPiece y P' q m i r)) (stuff (readMosaicPiece y P' q m j s)) := by
  refine Set.disjoint_left.mpr fun d hd hd' => ?_
  have hf : ∀ a, s ≠ .fresh a := by rintro a rfl; rw [stuff_fresh] at hd'; exact hd'
  have ho := (occurs_of hj hs).up hu
  have hn := named_of_occurs (occurs_of hi hr)
  have hij : i ≠ j := by
    rintro rfl
    obtain rfl := Option.some.inj (hi.symm.trans hj)
    have := hu.length.1; rw [child_length] at this; omega
  obtain ⟨c, hc⟩ := Sy.caller hn
  obtain ⟨c', hc'⟩ := Sy.caller (named_of_occurs (occurs_of hj hs))
  obtain ⟨e, -, -, he, k1, k2⟩ := below_birth hu hc'
  have hd1 := k1 (stuff_name hc' hj (Sy.valid j s hj) hs hd')
  rcases place_at hc hi (Sy.valid i r hi) rfl hr hd (k2 hd1) with h | ⟨-, -, h⟩
  · have hx := Covers.same E.symm hn (u := .birth b) ho h
    obtain ⟨w, hw⟩ := Sx.caller hn
    obtain ⟨w', hw'⟩ := Sx.caller (named_of_occurs (occurs_of hj hs))
    obtain ⟨e', -, -, he', k1', k2'⟩ := below_birth hu hw'
    obtain ⟨a1, a2⟩ := A.apart i r j s hi hj hij
    have hsw := swallow hw (Sx.valid i r hi) hx
    rcases witness Sx hj hs hf with ⟨d', h1, h2⟩ | ⟨t, h1, h2⟩
    · exact Set.disjoint_left.mp a1 (hsw.1 e' he' (k1' h2)) h1
    · exact a2 t ⟨hsw.2 t (k2' (k1' h2)), h1⟩
  · exact h e he hd1

/-- A triangle of a ring slice lies at one letter. -/
theorem letter_of {i r} (hr : isRing r = true) (hv : (readMosaicPiece x P q m i r).Valid P q m) {e z side runs}
    (he : (mosaicTrace x r.address)[(readMosaicPiece x P q m i r).first]? = some e)
    (hz : mosaicState x r.address (readMosaicPiece x P q m i r).first = some z) (_hs : e.step = .face side runs) {d}
    (hd : d ∈ stuff (readMosaicPiece x P q m i r)) : ∃ t, d = .inl t ∧ centreOf x t ∈ (readMosaicPiece x P q m i r).cell ∧
      ∃ o, centreOf x t ∈ (facePanel x.2.1 z e).slice o (o + 1) := by
  obtain ⟨t, rfl, ht⟩ : ∃ t, d = .inl t ∧ centreOf x t ∈ (readMosaicPiece x P q m i r).cell := by
    rcases stuff_cases hd with h | h
    · exfalso; cases r <;> simp [isRing] at hr <;> simp [MosaicPiece.ownedDarts, request_eq] at h
    · exact h
  refine ⟨t, rfl, ht, ?_⟩
  obtain ⟨-, e', z', side', runs', -, he', hz', -, -, -, -, -, h⟩ := ring_read hr hv
  obtain rfl := Option.some.inj (he.symm.trans he')
  obtain rfl := Option.some.inj (hz.symm.trans hz')
  have h7 : ∃ lo hi, centreOf x t ∈ (facePanel x.2.1 z e).slice lo hi := by
    rcases h with h | ⟨-, -, h⟩ <;> rw [h] at ht <;> exact ⟨_, _, ht⟩
  obtain ⟨lo, hi, h7⟩ := h7
  obtain ⟨o, -, -, k3⟩ := slice_one _ h7
  exact ⟨o, k3 ⟨P874.centre, rfl⟩⟩

/-- Two bridge requests at one step are not admissible. -/
theorem bridges_apart (S : Sit x P q m) {i j a ε ε'} (hi : q[i]? = some (.bridge a ε)) (hj : q[j]? = some (.bridge a ε'))
    (hf : (readMosaicPiece x P q m i (.bridge a ε)).first = (readMosaicPiece x P q m j (.bridge a ε')).first) :
    ¬ Disjoint (readMosaicPiece x P q m i (.bridge a ε)).ownedDarts (readMosaicPiece x P q m j (.bridge a ε')).ownedDarts := by
  obtain ⟨e, z, d, -, hz, -, -, hd, ho⟩ := bridge_dart (S.valid i _ hi)
  obtain ⟨e', z', d', -, hz', -, -, hd', ho'⟩ := bridge_dart (S.valid j _ hj)
  rw [hf] at hz
  obtain rfl := Option.some.inj (hz.symm.trans hz')
  obtain rfl := P656.sideNumber_injective (hd.trans hd'.symm)
  exact fun h => Set.disjoint_left.mp h ho ho'

/-- Two pieces of one caller. -/
theorem beside (A : Adm x P q m) (Sx : Sit x P q m) (Sy : Sit y P' q m) (E : Same x P y P' q m) {i j r s}
    (hi : q[i]? = some r) (hj : q[j]? = some s) (hr : ¬ IsCentral r) (hs : ¬ IsCentral s) (hij : i ≠ j)
    (ha : r.address = s.address) :
    Disjoint (stuff (readMosaicPiece y P' q m i r)) (stuff (readMosaicPiece y P' q m j s)) := by
  refine Set.disjoint_left.mpr fun d hd hd' => ?_
  have hvi := Sy.valid i r hi
  have hvj := Sy.valid j s hj
  obtain ⟨c, hc⟩ := Sy.caller (named_of_occurs (occurs_of hj hs))
  have hsep := separate_of Sx Sy E hi hj (A.separate i r j s hi hj hij)
  have hl : ∀ {k u}, q[k]? = some u → u.address = s.address → u.isJump = true →
      (readMosaicPiece y P' q m k u).last = (readMosaicPiece y P' q m k u).first + 1 := by
    intro k u hk hu hj
    obtain ⟨-, -, -, -, h, -⟩ := jump_read hc hj hu (Sy.valid k u hk)
    exact h
  -- a dart of a sweep or jump is taken off at a step of its interval
  have loc : ∀ {k u d}, q[k]? = some u → u.address = s.address → ¬ IsCentral u → d ∈ stuff (readMosaicPiece y P' q m k u) →
      ((u.isSweep = true ∨ u.isJump = true) ∧ ∃ l, (readMosaicPiece y P' q m k u).first ≤ l ∧
        l < (readMosaicPiece y P' q m k u).last ∧ d ∈ At y s.address l) ∨
      ((∃ t, u = .terminal s.address t) ∧ d ∈ St y s.address (readMosaicPiece y P' q m k u).first) := by
    intro k u d hk hu hnc hd
    rcases place hc hk (Sy.valid k u hk) hu hnc hd with ⟨l, ⟨-, h⟩, h2⟩ | ⟨h, h2⟩ | ⟨h, e, -, h2, -⟩
    · rw [firstAt_eq hk, lastAt_eq hk] at h
      rcases h with ⟨⟨a, b, rfl⟩, h3, h4⟩ | ⟨h, h3⟩
      · exact .inl ⟨.inl rfl, l, h3, h4, h2⟩
      · refine .inr ⟨h, ?_⟩
        obtain ⟨t, rfl⟩ := h
        obtain ⟨z, hz⟩ := terminal_state (Sy.valid k _ hk)
        obtain ⟨w, hw, hd'⟩ := at_sub _ h2
        exact ⟨z, hz, (state_anti hc h3 hz hw).2 hd'⟩
    · rw [firstAt_eq hk] at h2
      exact .inr ⟨h, h2⟩
    · rw [firstAt_eq hk] at h2
      exact .inl ⟨.inr h, _, le_rfl, by rw [hl hk hu h]; exact Nat.lt_succ_self _, h2⟩
  unfold MosaicPiece.Separate at hsep
  rw [request_eq, request_eq] at hsep
  rcases loc hi ha hr hd with ⟨h1, l, a1, a2, a3⟩ | ⟨⟨t, rfl⟩, a3⟩ <;>
    rcases loc hj rfl hs hd' with ⟨h2, l', b1, b2, b3⟩ | ⟨⟨t', ht'⟩, b3⟩
  · have hll : l = l' := by
      by_contra h
      exact Set.disjoint_left.mp (at_disj hc h) a3 b3
    subst hll
    have h3 : (readMosaicPiece y P' q m i r).last ≤ (readMosaicPiece y P' q m j s).first ∨
        (readMosaicPiece y P' q m j s).last ≤ (readMosaicPiece y P' q m i r).first ∨
        (r.isJump = true ∧ s.isJump = true ∧ (readMosaicPiece y P' q m i r).first = (readMosaicPiece y P' q m j s).first ∧
          ((readMosaicPiece y P' q m i r).outerStop ≤ (readMosaicPiece y P' q m j s).outerStart ∨
            (readMosaicPiece y P' q m j s).outerStop ≤ (readMosaicPiece y P' q m i r).outerStart)) := by
      cases r <;> cases s <;> first
        | exact hsep ha
        | (exfalso; simp [MosaicRequest.isSweep, MosaicRequest.isJump] at h1 h2)
    rcases h3 with h3 | h3 | ⟨j1, j2, hf, ho⟩
    · omega
    · omega
    · -- a ring and a bridge cannot be at one step
      have mix : ∀ {k k' a ε u}, q[k]? = some (.bridge a ε) → q[k']? = some u → isRing u = true → u.address = a →
          (readMosaicPiece y P' q m k (.bridge a ε)).first = (readMosaicPiece y P' q m k' u).first → False := by
        intro k k' a ε u hk hk' hu hau hff
        obtain ⟨e, -, -, he, -, hst, -⟩ := bridge_dart (Sy.valid k _ hk)
        obtain ⟨-, e', -, side, runs, -, he', -, -, -, hst', -⟩ := ring_read hu (Sy.valid k' u hk')
        rw [hau, ← hff] at he'
        obtain rfl := Option.some.inj (he.symm.trans he')
        exact hst _ _ hst'
      by_cases r1 : isRing r = true
      · by_cases r2 : isRing s = true
        · obtain ⟨-, e, z, side, runs, -, he, hz, -, -, hst, -⟩ := ring_read r1 hvi
          obtain ⟨t, rfl, ht, o, ho1⟩ := letter_of r1 hvi he hz hst hd
          obtain ⟨-, -, -, k⟩ := ring_at r1 hvi he hz hst
          rw [ha, hf] at he hz
          obtain ⟨t', ht1, ht', -⟩ := letter_of r2 hvj he hz hst hd'
          cases ht1
          obtain ⟨-, -, -, k'⟩ := ring_at r2 hvj he hz hst
          have := k ht ho1
          have := k' ht' ho1
          omega
        · cases s with
          | bridge a ε => exact mix hj hi r1 ha hf.symm
          | _ => first | exact (r2 rfl).elim | simp [MosaicRequest.isJump] at j2
      · cases r with
        | bridge a ε =>
          by_cases r2 : isRing s = true
          · exact mix hi hj r2 ha.symm hf
          · cases s with
            | bridge a' ε' =>
              obtain rfl : a = a' := ha
              have w : Works q a i (.bridge a ε) := ⟨hi, rfl, .inr (.inl rfl)⟩
              have w' : Works q a j (.bridge a ε') := ⟨hj, rfl, .inr (.inl rfl)⟩
              exact bridges_apart Sx hi hj ((first_first E w w').2 hf) (A.apart i _ j _ hi hj hij).1
            | _ => first | exact (r2 rfl).elim | simp [MosaicRequest.isJump] at j2
        | _ => first | exact (r1 rfl).elim | simp [MosaicRequest.isJump] at j1
  · have h3 : (readMosaicPiece y P' q m i r).last ≤ (readMosaicPiece y P' q m j s).first := by
      obtain ⟨b, t, rfl⟩ : ∃ b t, s = .terminal b t := ⟨_, _, ht'⟩
      cases r <;> first
        | exact hsep ha
        | (exfalso; simp [MosaicRequest.isSweep, MosaicRequest.isJump] at h1)
    exact Set.disjoint_left.mp (at_st hc (a2.trans_le h3)) a3 b3
  · have h3 : (readMosaicPiece y P' q m j s).last ≤ (readMosaicPiece y P' q m i (.terminal s.address t)).first := by
      cases s <;> first
        | exact hsep rfl
        | (exfalso; simp [MosaicRequest.isSweep, MosaicRequest.isJump] at h2)
    exact Set.disjoint_left.mp (at_st hc (b2.trans_le h3)) b3 a3
  · obtain ⟨b, t, rfl⟩ : ∃ b t, s = .terminal b t := ⟨_, _, ht'⟩
    exact hsep rfl

/-- **The pieces of the second stage have nothing in common.** -/
theorem stuff_disj (A : Adm x P q m) (Sx : Sit x P q m) (B : Births x q) (Sy : Sit y P' q m) (E : Same x P y P' q m)
    {i j r s} (hi : q[i]? = some r) (hj : q[j]? = some s) (hij : i ≠ j) :
    Disjoint (stuff (readMosaicPiece y P' q m i r)) (stuff (readMosaicPiece y P' q m j s)) := by
  obtain ⟨c0, hc0⟩ := Sy.caller (n := []) (.inl rfl)
  obtain ⟨pair, hp⟩ := cut_of hc0
  have cen : ∀ {k k' t u v}, q[k]? = some (.central t u) → q[k']? = some v → ¬ IsCentral v →
      Disjoint (stuff (readMosaicPiece y P' q m k (.central t u))) (stuff (readMosaicPiece y P' q m k' v)) := by
    intro k k' t u v hk hk' hv
    refine Set.disjoint_left.mpr fun d hd hd' => ?_
    obtain ⟨c, hc⟩ := Sy.caller (named_of_occurs (occurs_of hk' hv))
    have h1 := in_roots hp hc (stuff_name hc hk' (Sy.valid _ _ hk') hv hd')
    rcases stuff_cases hd with h | ⟨t', rfl, h⟩
    · exact h.elim
    · exact (P874.central_split y hp).2.2.2 _ _ t' h h1
  by_cases hr : IsCentral r <;> by_cases hs : IsCentral s
  · obtain ⟨t, u, rfl⟩ := hr
    obtain ⟨t', u', rfl⟩ := hs
    have h : _ ∨ _ := separate_of Sx Sy E hi hj (A.separate i _ j _ hi hj hij)
    refine Set.disjoint_left.mpr fun d hd hd' => ?_
    rcases stuff_cases hd with h1 | ⟨t1, rfl, h1⟩
    · exact h1.elim
    rcases stuff_cases hd' with h2 | ⟨t2, h3, h2⟩
    · exact h2.elim
    cases h3
    obtain ⟨o, a1, a2, a3, a4⟩ := central_letter h1 h2
    omega
  · obtain ⟨t, u, rfl⟩ := hr
    exact cen hi hj hs
  · obtain ⟨t, u, rfl⟩ := hs
    exact (cen hj hi hr).symm
  · obtain ⟨c, hc⟩ := Sy.caller (named_of_occurs (occurs_of hi hr))
    obtain ⟨c', hc'⟩ := Sy.caller (named_of_occurs (occurs_of hj hs))
    rcases nest Sy (B.same E) (named_of_occurs (occurs_of hi hr)) (named_of_occurs (occurs_of hj hs)) with h | ⟨b, h⟩ | ⟨b, h⟩ | h
    · exact beside A Sx Sy E hi hj hr hs hij h
    · exact above A Sx Sy E hi hj hr hs h
    · exact (above A Sx Sy E hj hi hs hr h).symm
    · exact h.mono (fun _ h => stuff_name hc hi (Sy.valid _ _ hi) hr h) (fun _ h => stuff_name hc' hj (Sy.valid _ _ hj) hs h)

end CriticalFK.P1514
