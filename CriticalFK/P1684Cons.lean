import CriticalFK.P1684Use

/-! P1684: every entry of a consuming interface has a place in the state of its piece. -/
noncomputable section
open Set
open scoped Classical BigOperators
namespace CriticalFK.P1684
open I01 S03 P872 P873 P875 P1514 P1683
open P865 hiding reqs

variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks}

theorem busy_self {i : ℕ} {r : MosaicRequest} (hi : (reqs c)[i]? = some r) (h1 : ¬ IsCentral r) (h2 : ∀ a, r ≠ .fresh a) : Busy c r.address :=
  ⟨i, r, hi, h1, h2, .refl⟩

theorem first_here {i : ℕ} {r : MosaicRequest} (hi : (reqs c)[i]? = some r) (h1 : ¬ IsCentral r) (h2 : ∀ a, r ≠ .fresh a) :
    Here c x P m r.address (firstAt x P m (reqs c) i) := ⟨i, r, hi, rfl, h1, h2, .inl rfl⟩

/-- An entry of a side list of the state in front of the piece. -/
theorem cons_side (N : Nice c x P m) {i r} (hi : (reqs c)[i]? = some r) (h1 : ¬ IsCentral r) (h2 : ∀ a, r ≠ .fresh a) (h3 : ∀ a, r ≠ .terminal a .start) {z}
    (hz : mosaicState x r.address (firstAt x P m (reqs c) i) = some z) {k v b : ℕ} (hb : (sideOf k z.frame)[b]? = some v) :
    Cons c x P m v (ori k (sideOf k z.frame) b v) r.address (firstAt x P m (reqs c) i) := by
  obtain ⟨z', hz', vz, az⟩ := here_state N (first_here hi h1 h2)
  obtain rfl := Option.some.inj (hz.symm.trans hz')
  exact ⟨first_here hi h1 h2, busy_self hi h1 h2, z, hz, side_mem vz hb, .inl ⟨.inl ⟨i, r, hi, h1, h3, rfl⟩, read_side (fun w hw => (az w hw).1) hb⟩⟩

/-- The first entry of a side list is the active slot. -/
theorem side_zero {z : PeelState (ST1.representative x.2.1.1.1)} {k v b : ℕ} (hb : (sideOf k z.frame)[b]? = some v)
    (az : ∀ w ∈ P1630.even c x P m, w z.frame.active = 0) : b = 0 → ∀ w ∈ P1630.even c x P m, w v = 0 := by
  rintro rfl w hw
  have : v = z.frame.active := by unfold sideOf at hb; split_ifs at hb <;> simpa using hb.symm
  rw [this]; exact az w hw

theorem interface_at {i r} (hi : (reqs c)[i]? = some r) (b : Bool) (k : ℕ) : P876.interface x P c.key.requests m (i, b, k) =
    ((if b then (readMosaicPiece x P (reqs c) m i r).outputs else P876.pieceInputs (readMosaicPiece x P (reqs c) m i r))[k]?).getD [] := by
  simp only [P876.interface, piece_get hi]

theorem full_at {i r} (hi : (reqs c)[i]? = some r) (b : Bool) (k : ℕ) : fullInterface c.key.requests x P m (i, b, k) =
    ((fullPorts (readMosaicPiece x P (reqs c) m i r) b)[k]?).getD [] := by
  simp only [fullInterface, piece_get hi]

/-- **A consumed slot and its place.** -/
theorem consume (N : Nice c x P m) {i k v b : ℕ} (h : (v, b) ∈ P876.interface x P c.key.requests m (i, false, k)) :
    ∃ a T X, Cons c x P m v X a T ∧ Reads c x P m (fullInterface c.key.requests x P m (i, false, k)) k v b X ∧
      (b = 0 → ∀ w ∈ P1630.even c x P m, w v = 0) := by
  cases hi : (reqs c)[i]? with
  | none =>
    have : (finiteMosaicPieces x P c.key.requests m)[i]? = none := by rw [pieces_get, pieceAt, hi]; rfl
    simp [P876.interface, this] at h
  | some r =>
  rw [interface_at hi] at h
  rw [full_at hi]
  have hv := N.adm.valid i r hi
  simp only [Bool.false_eq_true, ite_false, fullPorts] at h ⊢
  cases r with
  | fresh a => simp [P876.pieceInputs, readMosaicPiece, MosaicPiece.inputs] at h
  | central a u => simp [P876.pieceInputs, readMosaicPiece, MosaicPiece.inputs] at h
  | sweep a t u =>
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hv.2.1
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hv.2.2.1
    have e1 : P876.pieceInputs (readMosaicPiece x P (reqs c) m i (.sweep a t u)) = z.freshSides w.disk.boundary := by
      change (match (readMosaicPiece x P (reqs c) m i (.sweep a t u)).before, (readMosaicPiece x P (reqs c) m i (.sweep a t u)).after with
        | some z, some w => z.freshSides w.disk.boundary
        | _, _ => []) = _
      rw [hz, hw]
    rw [e1] at h
    obtain ⟨h1, h2, -⟩ := fresh_get h
    have e2 : ((rawPorts (readMosaicPiece x P (reqs c) m i (.sweep a t u)) false)[k]?).getD [] = (sideOf k z.frame).zipIdx := by
      rw [← two_sides z h1]
      change ((((readMosaicPiece x P (reqs c) m i (.sweep a t u)).before.map fun z => _).getD [])[k]?).getD [] = _
      rw [hz]; rfl
    refine ⟨a, _, _, cons_side N hi (by rintro ⟨_, _, h⟩; cases h) (by rintro _ h; cases h) (by rintro _ h; cases h) (by rw [firstAt_eq hi]; exact hz) h2, .inl ⟨_, ?_, h2, rfl⟩, ?_⟩
    · exact e2
    · obtain ⟨z', hz', -, az⟩ := here_state N (first_here (x := x) (P := P) (m := m) hi (by rintro ⟨_, _, h⟩; cases h) (by rintro _ h; cases h))
      rw [firstAt_eq hi] at hz'
      obtain rfl := Option.some.inj (Eq.trans (Eq.symm hz) hz')
      exact side_zero h2 fun w hw => (az w hw).1
  | terminal a t =>
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hv.2.2.1
    have hz' : mosaicState x a (firstAt x P m (reqs c) i) = some z := by rw [firstAt_eq hi]; exact hz
    have H := first_here (x := x) (P := P) (m := m) hi (by rintro ⟨_, _, h⟩; cases h) (by rintro _ h; cases h)
    have hB := busy_self hi (by rintro ⟨_, _, h⟩; cases h) (by rintro _ h; cases h)
    obtain ⟨z', hz1, vz, az⟩ := here_state N H
    obtain rfl := Option.some.inj (hz'.symm.trans hz1)
    obtain ⟨d, hd, h0⟩ := trace_pos N (here_named H)
    have hd : mosaicCaller x a = some d := hd
    have hlast : (readMosaicPiece x P (reqs c) m i (.terminal a t)).last = firstAt x P m (reqs c) i := by rw [firstAt_eq hi]; rfl
    have e1 : P876.pieceInputs (readMosaicPiece x P (reqs c) m i (.terminal a t)) = if firstAt x P m (reqs c) i = 0 ∧ d.fresh = true then [z.disk.boundary.zipIdx] else
        [(z.frame.active :: z.frame.left.reverse ++ [z.frame.target]).zipIdx, sideLabels z.frame .right] := by
      change (match (readMosaicPiece x P (reqs c) m i (.terminal a t)).after with
        | some w => if (readMosaicPiece x P (reqs c) m i (.terminal a t)).last = 0 ∧ ((mosaicCaller x a).map FanCaller.fresh).getD false = true
          then [w.disk.boundary.zipIdx] else [(w.frame.active :: w.frame.left.reverse ++ [w.frame.target]).zipIdx, sideLabels w.frame .right]
        | none => []) = _
      rw [hz, hlast, hd]; simp only [Option.map_some, Option.getD_some]
    change ∃ a' T X, Cons c x P m v X a' T ∧
      Reads c x P m (((P876.pieceInputs (readMosaicPiece x P (reqs c) m i (.terminal a t)))[k]?).getD []) k v b X ∧ _
    rw [e1] at h ⊢
    split_ifs at h ⊢ with h1
    · -- a fresh disk which is kept whole
      have hk : k = 0 := by
        by_contra hk
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
        simp at h
      subst hk
      simp only [List.getElem?_cons_zero, Option.getD_some] at h ⊢
      have h2 := mem_zip.1 h
      have hdz : z.disk = d.disk := by
        have h3 := P874.requestState_zero hd
        rw [h1.1] at hz'
        obtain rfl := Option.some.inj (hz'.symm.trans h3)
        rfl
      refine ⟨a, _, ori 0 z.disk.boundary b v, ⟨H, hB, z, hz', List.mem_of_getElem? h2, .inr ⟨h1.1, d, b, hd, hdz ▸ h2, ?_⟩⟩, .inl ⟨_, rfl, h2, rfl⟩, ?_⟩
      · rw [← hdz]; rfl
      · rintro rfl w hw
        exact hw.1 _ (.inr ⟨_, List.mem_of_getElem? hi, d, hd, hdz ▸ h2⟩)
    · have hK : Known c x a := by
        by_cases ht : t = .start
        · subst ht
          have h4 : firstAt x P m (reqs c) i = 0 := by rw [firstAt_eq hi]; rfl
          refine .inr ⟨d, hd, ?_⟩
          simpa using fun h => h1 ⟨h4, h⟩
        · exact .inl ⟨i, _, hi, by rintro ⟨_, _, h⟩; (cases h), by rintro _ h; (cases h; exact ht rfl), rfl⟩
      have hk : k = 0 ∨ k = 1 := by
        by_contra hk
        push Not at hk
        obtain ⟨k, rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
        simp at h
      rcases hk with rfl | rfl
      · simp only [List.getElem?_cons_zero, Option.getD_some] at h ⊢
        have h2 := mem_zip.1 h
        obtain ⟨U, hU, G⟩ := read_left (c := c) (P := P) (m := m) (z := z) (by simp) h2
        refine ⟨a, _, _, ⟨H, hB, z, hz', hU.mem vz, .inl ⟨hK, U, hU, G⟩⟩, .inl ⟨_, rfl, h2, rfl⟩, ?_⟩
        rintro rfl w hw
        obtain rfl : z.frame.active = v := by simpa using h2
        exact (az w hw).1
      · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some] at h ⊢
        have h2 := mem_zip.1 h
        obtain ⟨U, hU, G⟩ := read_right (P := P) (m := m) (fun w hw => (az w hw).1) h2
        refine ⟨a, _, _, ⟨H, hB, z, hz', hU.mem vz, .inl ⟨hK, U, hU, G⟩⟩, .inl ⟨_, rfl, h2, rfl⟩, ?_⟩
        rintro rfl w hw
        obtain rfl : z.frame.active = v := by simpa using h2
        exact (az w hw).1
  | bridge a ε =>
    obtain ⟨z, e, hz, he, hb, hev⟩ := jump_before hi rfl hv
    rw [← firstAt_eq hi] at hz he
    have e1 : P876.pieceInputs (readMosaicPiece x P (reqs c) m i (.bridge a ε)) =
        (z.freshSides (e.after.disk.boundary ++ e.child.boundary)).map fun l => l.map fun a => (a.1, 0) := by
      unfold P876.pieceInputs MosaicPiece.inputs
      simp only [request_eq, hb, hev, List.head?_cons]
      simp [Function.comp_def]
    simp only [request_eq]
    rw [e1] at h ⊢
    have mem : ∀ v' b', (v', b') ∈ (((z.freshSides (e.after.disk.boundary ++ e.child.boundary)).map fun l => l.map fun a => (a.1, 0))[k]?).getD [] →
        b' = 0 ∧ v' ∈ z.disk.boundary ∧ v' ∉ e.after.disk.boundary ++ e.child.boundary := by
      intro v' b' h
      rw [List.getElem?_map] at h
      cases hk : (z.freshSides (e.after.disk.boundary ++ e.child.boundary))[k]? with
      | none => simp [hk] at h
      | some L =>
        simp only [hk, Option.map_some, Option.getD_some, List.mem_map] at h
        obtain ⟨⟨v1, b1⟩, h1, h2⟩ := h
        cases h2
        obtain ⟨-, h3, h4⟩ := fresh_get (z := z) (E := e.after.disk.boundary ++ e.child.boundary) (k := k) (v := v1) (b := b1) (by rw [hk]; exact h1)
        obtain ⟨z', hz1, vz, -⟩ := here_state N (first_here (x := x) (P := P) (m := m) hi (by rintro ⟨_, _, h⟩; cases h) (by rintro _ h; cases h))
        obtain rfl := Option.some.inj (hz.symm.trans hz1)
        exact ⟨rfl, side_mem vz h3, h4⟩
    obtain ⟨rfl, h1, h2⟩ := mem v b h
    obtain ⟨wv, U, hU, G⟩ := glued_place N hi hz he hb hev h1 h2
    refine ⟨a, _, U, ⟨first_here hi (by rintro ⟨_, _, h⟩; cases h) (by rintro _ h; cases h), busy_self hi (by rintro ⟨_, _, h⟩; cases h) (by rintro _ h; cases h), z, hz, h1,
      .inl ⟨.inl ⟨i, _, hi, by rintro ⟨_, _, h⟩; (cases h), by rintro _ h; (cases h), rfl⟩, U, hU, Near.refl _⟩⟩, .inr ⟨rfl, wv, fun w hw => ?_, G⟩, fun _ => wv⟩
    rw [total_apply]
    refine List.sum_eq_zero fun y hy => ?_
    obtain ⟨v', h3, rfl⟩ := List.mem_map.1 hy
    obtain ⟨⟨v1, b1⟩, h4, rfl⟩ := List.mem_map.1 h3
    obtain ⟨-, h5, h6⟩ := mem v1 b1 (List.mem_filter.1 h4).1
    exact (glued_place N hi hz he hb hev h5 h6).1 w hw
  | face a ε | chunk a ε t u =>
    obtain ⟨z, e, hz, he, hb, hev⟩ := jump_before hi rfl hv
    rw [← firstAt_eq hi] at hz he
    have h0 : (v, b) ∈ ((z.freshSides (e.after.disk.boundary ++ e.child.boundary))[k]?).getD [] := by
      have hq := h
      unfold P876.pieceInputs MosaicPiece.inputs at hq
      simp only [request_eq, hb, hev, List.head?_cons] at hq
      split_ifs at hq
      · exact hq
      · simp at hq
    obtain ⟨h1, h2, -⟩ := fresh_get h0
    refine ⟨a, _, _, cons_side N hi (by rintro ⟨_, _, h⟩; cases h) (by rintro _ h; cases h) (by rintro _ h; cases h) hz h2, .inl ⟨_, ?_, h2, rfl⟩, ?_⟩
    swap
    · obtain ⟨z', hz', -, az⟩ := here_state N (first_here (x := x) (P := P) (m := m) hi (by rintro ⟨_, _, h⟩; cases h) (by rintro _ h; cases h))
      obtain rfl := Option.some.inj (Eq.trans (Eq.symm hz) hz')
      exact side_zero h2 fun w hw => (az w hw).1
    unfold rawPorts
    simp only [request_eq, hb, Option.map_some, Option.getD_some, Bool.false_eq_true, ite_false]
    exact two_sides z h1

end CriticalFK.P1684
