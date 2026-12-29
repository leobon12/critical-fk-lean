import CriticalFK.P1686Few

/-! P1686: one outer and one inner slot of a slice, both without a role, give the weight of an outer coordinate. Every other
coordinate of at most its rank is read before the ring is exposed, or on other slices. No probability. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1686
open I01 S03 P872 P873 P865 P1343 P875
open P880 (chunkSlots)

variable {x : PalmSample} {P : ℝ} {m : MosaicMarks} {c : FiniteChartCode}

theorem first_nodup (hx : c.Realized x P m) {i l : Fin c.key.schema.first.length} {j : ℕ}
    (hi : c.key.schema.first[i] = .outer j) (hl : c.key.schema.first[l] = .outer j) : l = i := by
  have h0 := hx.1.2.2.2.2.2.2.2.1
  set A := (mosaicSchema (mosaicRequests c.key.requests)).first.filter (fun a => match a with | .freshMark _ _ => false | _ => true)
  have hA : A.Nodup := h0.filter _
  have e : c.key.schema.first = A ++ c.key.marks.map (fun a => S12.CoordinateKey.freshMark (Encodable.encode a.1) a.2) := rfl
  have key : ∀ k : Fin c.key.schema.first.length, c.key.schema.first[k] = .outer j → A[k.val]? = some (.outer j) := by
    intro k hk
    have h1 : c.key.schema.first[k.val]? = some (.outer j) := by
      rw [List.getElem?_eq_getElem k.isLt]; exact congrArg some hk
    replace h1 := (congrArg (fun L : List S12.CoordinateKey => L[k.val]?) e).symm.trans h1
    rcases Nat.lt_or_ge k.val A.length with h | h
    · rwa [List.getElem?_append_left h] at h1
    · rw [List.getElem?_append_right h] at h1
      have h2 := List.mem_of_getElem? h1
      simp at h2
  have h1 := key i hi
  have h2 := key l hl
  exact Fin.ext ((hA.getElem?_inj (List.getElem?_eq_some_iff.1 h2).1).1 (h2.trans h1.symm))

/-- The birth of a mark is a caller at or above one with requests. -/
theorem mark_known (hx : c.Realized x P m) {k : BirthMark} (hk : k ∈ c.key.marks) : Known (mosaicRequests c.key.requests) k.1 := by
  have e : c.key = chartKey x c.key.requests := (congrArg FiniteChartCode.key hx.2).symm
  have e' : c.key.marks = chartMarkKeys x c.key.requests := congrArg SlotChartKey.marks e
  rw [e'] at hk
  obtain ⟨r, hr, hk⟩ := List.mem_flatMap.1 (List.mem_dedup.1 hk)
  have use : ∀ r : MosaicRequest, ¬ IsCentral r → r ∈ reqs c → k ∈ callerMarkKeys x r.address → Known (mosaicRequests c.key.requests) k.1 := by
    intro r hc hr hk
    have ho : Occurs (mosaicRequests c.key.requests) r.address := ⟨r, hr, hc, .refl⟩
    have h1 : k.1 = poolBirth x r.address := by
      unfold callerMarkKeys at hk
      rcases List.mem_cons.1 hk with rfl | hk
      · rfl
      · obtain ⟨j, -, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 hk)
        rfl
    rw [h1]
    unfold poolBirth
    split
    · exact .inl ho
    · exact known_take ho _
  split at hk
  · simp at hk
  · simp at hk
  · next h1 h2 => exact use r (fun ⟨t, u, h⟩ => h2 t u h) hr hk

theorem child_sub {k : ℕ} {y : FiniteSample k} {z : PeelState (ST1.representative y.1.1)} {e : PeelEvent (ST1.representative y.1.1)}
    (h : IsPeelEvent y z e) {s j} (hs : e.step = .bridge s j) {v : ℕ} (hv : v ∈ e.child.boundary) : v ∈ z.disk.boundary := by
  by_contra hn
  obtain ⟨d, hd, -, -, H⟩ := P1683.bridge_total h hs
  have := H (Finsupp.single v 1)
  have ha : z.frame.active ∈ z.disk.boundary := P874.active_boundary h.1
  rw [total_none hn, total_one (P876.child_nodup h) hv, Finsupp.single_apply, Finsupp.single_apply,
    ite_eq_right (fun h : v = d => hn (h ▸ hd)), ite_eq_right (fun h : v = z.frame.active => hn (h ▸ ha)), P876.total_single] at this
  have h0 : (0:ℤ) ≤ (e.after.disk.boundary.count v : ℤ) * 1 := by positivity
  omega

theorem side_none {n : S12.Address} {d} (hd : mosaicCaller x n = some d) {l z} (hz : mosaicState x n l = some z) (hv : z.Valid)
    {v : ℕ} (h : v ∉ z.disk.boundary) (s : F14.Side) : total (z.frame.sideList s) (Finsupp.single v 1) = 0 :=
  total_none fun h1 => h (P1312.frame_boundary hd hz (P874.valid_pos hv) (.inr (.inr ⟨s, h1⟩)))

/-- The slot is of a ring of the caller `n` at the step `l`; everything of smaller or equal rank does not see it. -/
theorem ring_unseen (hx : c.Realized x P m) {n : S12.Address} (hn : Occurs (mosaicRequests c.key.requests) n) {l v : ℕ} (hr : RingLabel x n l v)
    {k : S12.CoordinateKey} (hk : k ∈ c.key.schema.first) (ho : ∀ j, k ≠ .outer j)
    (hle : birthRank c.key.requests x P m k ≤ toLex (n.length + 1, 2 * l + 1)) :
    keyCount c.key.requests x P m k (Finsupp.single v 1) = 0 := by
  have A := fine_of hx.1
  have U := unique_of hx.1
  obtain ⟨d, hd⟩ : ∃ d, mosaicCaller x n = some d := by
    obtain ⟨z, e, hz, -⟩ := hr; exact P1118.caller_of_state hz
  have sweep : ∀ s j, birthRank c.key.requests x P m (.sweepLeft j) ≤ toLex (n.length + 1, 2 * l + 1) →
      sideCount c.key.requests x P m s j (Finsupp.single v 1) = 0 := by
    intro s j hle
    unfold sideCount
    simp only [birthRank] at hle
    cases hp : pieceWithSweep (finiteMosaicPieces x P c.key.requests m) j with
    | none => rfl
    | some p =>
      rw [hp, Option.map_some, Option.getD_some, Prod.Lex.toLex_le_toLex] at hle
      obtain ⟨h1, h2⟩ := List.mem_filter.1 (List.mem_of_getElem? hp)
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 h1
      obtain ⟨r, hr', rfl⟩ := piece_get hi
      rw [request_eq] at h2 hle
      obtain ⟨a, t, u, rfl⟩ : ∃ a t u, r = .sweep a t u := by cases r <;> simp_all [MosaicRequest.isSweep]
      have hv := A.valid i _ hr'
      have hocc : Occurs (mosaicRequests c.key.requests) a := occurs_of hr' (by rintro ⟨_, _, h⟩; cases h)
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hv.2.1
      obtain ⟨z', hz'⟩ := Option.isSome_iff_exists.mp hv.2.2.1
      have s1 : mosaicState x a (readMosaicPiece x P (mosaicRequests c.key.requests) m i (.sweep a t u)).first = some z := hz
      have s2 : mosaicState x a (readMosaicPiece x P (mosaicRequests c.key.requests) m i (.sweep a t u)).last = some z' := hz'
      have hlt : (readMosaicPiece x P (mosaicRequests c.key.requests) m i (.sweep a t u)).first < (readMosaicPiece x P (mosaicRequests c.key.requests) m i (.sweep a t u)).last :=
        hv.2.2.2.2.2.1
      have h3 : (((mosaicTrace x a).drop (readMosaicPiece x P (mosaicRequests c.key.requests) m i (.sweep a t u)).first).take
        ((readMosaicPiece x P (mosaicRequests c.key.requests) m i (.sweep a t u)).last - (readMosaicPiece x P (mosaicRequests c.key.requests) m i (.sweep a t u)).first)).length =
        (readMosaicPiece x P (mosaicRequests c.key.requests) m i (.sweep a t u)).last - (readMosaicPiece x P (mosaicRequests c.key.requests) m i (.sweep a t u)).first := hv.2.2.2.2.2.2
      rw [List.length_take, List.length_drop] at h3
      obtain ⟨d', hd'⟩ := P1118.caller_of_state s1
      have v1 := state_valid hd' s1 (.inr (by omega))
      have v2 := state_valid hd' s2 (.inl (by omega))
      simp only [MosaicRequest.address] at hle
      have o1 := off_state U hn (.inl hocc) hd hr s1 (by
        rcases hle with h | h
        · exact .inl (by omega)
        · exact .inr ⟨by omega, fun _ => by omega⟩)
      have o2 := off_state U hn (.inl hocc) hd hr s2 (by
        rcases hle with h | h
        · exact .inl (by omega)
        · exact .inr ⟨by omega, fun _ => by omega⟩)
      change ((((readMosaicPiece x P (mosaicRequests c.key.requests) m i (.sweep a t u)).after.map fun z => total (z.frame.sideList s)).getD 0) -
        (((readMosaicPiece x P (mosaicRequests c.key.requests) m i (.sweep a t u)).before.map fun z => total (z.frame.sideList s)).getD 0)) _ = 0
      rw [hz, hz', Option.map_some, Option.map_some, Option.getD_some, Option.getD_some, LinearMap.sub_apply,
        side_none hd' s1 v1 o1, side_none hd' s2 v2 o2, sub_self]
  cases k with
  | outer j => exact absurd rfl (ho j)
  | sweepLeft j => exact sweep .left j hle
  | sweepRight j => exact sweep .right j hle
  | bridge i =>
    obtain ⟨i', hi'⟩ := List.mem_iff_getElem.1 hk
    obtain ⟨hi1, hi2⟩ := hi'
    obtain ⟨n', a, ε, h1, h2⟩ := P876.bridge_key (c := c) (i := ⟨i', hi1⟩) (by
      show P553.coordinateFamily c.key.schema.first[i'] = 1
      rw [hi2]; rfl)
    have h1' : S12.CoordinateKey.bridge i = .bridge n' := hi2.symm.trans h1
    cases h1'
    have hv := A.valid i _ h2
    obtain ⟨e, s, j, he, hs, -, ht⟩ := bridge_kind hv
    obtain ⟨d', hd'⟩ := P1118.caller_of_trace ht
    obtain ⟨z, hz, hpe, -⟩ := step_data hd' ht
    have hg : (finiteMosaicPieces x P c.key.requests m)[i]? = some (readMosaicPiece x P (mosaicRequests c.key.requests) m i (.bridge a ε)) := by
      rw [pieces_get, pieceAt, h2]; rfl
    simp only [birthRank, hg, Option.map_some, Option.getD_some, request_eq, MosaicRequest.address, Prod.Lex.toLex_le_toLex] at hle
    have o1 := off_state U hn (.inl (occurs_of h2 (by rintro ⟨_, _, h⟩; cases h))) hd hr hz (by
      rcases hle with h | h
      · exact .inl (by simp only [MosaicRequest.address]; omega)
      · exact .inr ⟨by simp only [MosaicRequest.address]; omega, fun _ => by omega⟩)
    simp only [keyCount, bridgeCount, hg, Option.bind_some, he, List.head?_cons, hs]
    exact total_none fun h => o1 (child_sub hpe hs h)
  | freshMark b j =>
    have hmk : ∃ k ∈ c.key.marks, Encodable.encode k.1 = b ∧ k.2 = j := by
      rcases List.mem_append.1 hk with h | h
      · have := (List.mem_filter.1 h).2; simp at this
      · obtain ⟨k, hk', h⟩ := List.mem_map.1 h
        cases h; exact ⟨k, hk', rfl, rfl⟩
    obtain ⟨⟨a, j'⟩, hka, rfl, rfl⟩ := hmk
    have hK := mark_known hx hka
    simp only [birthRank, Encodable.encodek, Option.getD_some, Prod.Lex.toLex_le_toLex] at hle
    simp only [keyCount, markCount, Encodable.encodek, Option.getD_some]
    cases hc' : mosaicCaller x a with
    | none => rfl
    | some d' =>
      obtain ⟨o1, o2⟩ := off_birth U hn hK hd hr hc' (by dsimp only; rcases hle with h | h <;> omega)
      cases j' with
      | zero => exact total_none fun h => o1 (List.mem_of_mem_take h)
      | succ j' =>
        dsimp only
        cases d'.targetAt x.2.1 j' with
        | none => rfl
        | some t => exact total_none fun h => o2 (List.mem_of_mem_take h)

/-- In the central ring only central slices have so small a rank; the others are missing. -/
theorem central_unseen {k : S12.CoordinateKey} (hk : k ∈ c.key.schema.first) (ho : ∀ j, k ≠ .outer j)
    (hle : birthRank c.key.requests x P m k ≤ toLex (0, 0)) (w : Weight) : keyCount c.key.requests x P m k w = 0 := by
  have no : ∀ {a b : ℕ}, toLex (a + 1, b) ≤ (toLex (0, 0) : ℕ ×ₗ ℕ) → False := by
    intro a b h
    rw [Prod.Lex.toLex_le_toLex] at h
    rcases h with h | h
    · exact absurd h (Nat.not_lt_zero _)
    · exact absurd h.1 (Nat.succ_ne_zero _)
  cases k with
  | outer j => exact absurd rfl (ho j)
  | freshMark b j => exact (no hle).elim
  | bridge i =>
    simp only [birthRank] at hle
    cases h : (finiteMosaicPieces x P c.key.requests m)[i]? with
    | none => simp [keyCount, bridgeCount, h]
    | some p => rw [h] at hle; exact (no hle).elim
  | sweepLeft i =>
    simp only [birthRank] at hle
    cases h : pieceWithSweep (finiteMosaicPieces x P c.key.requests m) i with
    | none => simp [keyCount, sideCount, h]
    | some p => rw [h] at hle; exact (no hle).elim
  | sweepRight i =>
    simp only [birthRank] at hle
    cases h : pieceWithSweep (finiteMosaicPieces x P c.key.requests m) i with
    | none => simp [keyCount, sideCount, h]
    | some p => rw [h] at hle; exact (no hle).elim

/-- **The weight of an outer coordinate.** -/
theorem straddle (hx : c.Realized x P m) {i : Fin c.key.schema.first.length} {j : ℕ} (hi : c.key.schema.first[i] = .outer j)
    {p : MosaicPiece x} (hp : pieceWithChunk (finiteMosaicPieces x P c.key.requests m) j = some p) {a b : ℕ}
    (ha : a ∈ chunkSlots p true) (hb : b ∈ chunkSlots p false) (hna : ¬ P1630.Taboo c x P m a) (hnb : ¬ P1630.Taboo c x P m b) :
    ∃ w ∈ P1630.even c x P m, coordinateCount c x P m w i = 1 ∧ ∀ l : Fin c.key.schema.first.length, l ≠ i →
      birthRank c.key.requests x P m c.key.schema.first[l] ≤ birthRank c.key.requests x P m c.key.schema.first[i] →
        coordinateCount c x P m w l = 0 := by
  have A := fine_of hx.1
  have U := unique_of hx.1
  obtain ⟨i0, r, hi0, hr, rfl⟩ := chunk_piece hp
  have hv := A.valid i0 r hi0
  have T := chunk_tidy hr hv
  -- the counts of the slices
  have other : ∀ {o o' : Bool} {v j' : ℕ}, v ∈ chunkSlots (readMosaicPiece x P (mosaicRequests c.key.requests) m i0 r) o → j' ≠ j →
      ringCount c.key.requests x P m o' j' (Finsupp.single v 1) = 0 := by
    intro o o' v j' hv' hj
    unfold ringCount
    cases hp' : pieceWithChunk (finiteMosaicPieces x P c.key.requests m) j' with
    | none => rfl
    | some p' => exact total_none fun h => numbers_apart A U (Ne.symm hj) hp hp' hv' h
  have own : ∀ {o : Bool} {v : ℕ}, v ∈ chunkSlots (readMosaicPiece x P (mosaicRequests c.key.requests) m i0 r) o →
      ringCount c.key.requests x P m o j (Finsupp.single v 1) = 1 := by
    intro o v hv'
    simp only [ringCount, hp]
    exact total_one (slots_nodup T _ _ _) hv'
  have cross : ∀ {o o' : Bool} {v : ℕ}, o ≠ o' → v ∈ chunkSlots (readMosaicPiece x P (mosaicRequests c.key.requests) m i0 r) o →
      ringCount c.key.requests x P m o' j (Finsupp.single v 1) = 0 := by
    intro o o' v hne hv'
    simp only [ringCount, hp]
    exact total_none fun h => hne (slots_apart T hv' h).1
  -- the other coordinates
  have unseen : ∀ {o : Bool} {v : ℕ}, v ∈ chunkSlots (readMosaicPiece x P (mosaicRequests c.key.requests) m i0 r) o →
      ∀ l : Fin c.key.schema.first.length, l ≠ i →
      birthRank c.key.requests x P m c.key.schema.first[l] ≤ birthRank c.key.requests x P m c.key.schema.first[i] →
      keyCount c.key.requests x P m c.key.schema.first[l] (Finsupp.single v 1) = 0 := by
    intro o v hv' l hl hle
    have hk : c.key.schema.first[l] ∈ c.key.schema.first := List.getElem_mem l.isLt
    by_cases ho : ∃ j', c.key.schema.first[l] = .outer j'
    · obtain ⟨j', hj'⟩ := ho
      rw [hj']
      exact other hv' fun h => hl (first_nodup hx hi (h ▸ hj'))
    · push Not at ho
      rw [hi] at hle
      simp only [birthRank, hp, Option.map_some, Option.getD_some, request_eq] at hle
      rcases isChunk_cases hr with hr' | ⟨t, u, rfl⟩
      · refine ring_unseen hx (occurs_of hi0 (ring_jump hr').2) (chunk_label hr' hv hv') hk ho ?_
        cases r <;> first | exact hle | cases hr'
      · exact central_unseen hk ho hle _
  have hab : a ≠ b := fun h => absurd (slots_apart T ha (h ▸ hb)).1 (by decide)
  refine ⟨Finsupp.single a 1 + Finsupp.single b 1, ⟨fun t ht => ?_, fun j' _ => ?_⟩, ?_, fun l hl hle => ?_⟩
  · have h1 : a ≠ t := fun h => hna (h ▸ ht)
    have h2 : b ≠ t := fun h => hnb (h ▸ ht)
    simp [h1, h2]
  · by_cases hj : j' = j
    · subst hj
      rw [map_add, map_add, own ha, own hb, cross (by decide) ha, cross (by decide) hb]; rfl
    · rw [map_add, map_add, other ha hj, other hb hj, other ha hj, other hb hj]
  · change keyCount c.key.requests x P m c.key.schema.first[i] _ = 1
    rw [hi, map_add]
    change ringCount c.key.requests x P m true j _ + ringCount c.key.requests x P m true j _ = 1
    rw [own ha, cross (by decide) hb]; rfl
  · change keyCount c.key.requests x P m c.key.schema.first[l] _ = 0
    rw [map_add, unseen ha l hl hle, unseen hb l hl hle]; rfl

end CriticalFK.P1686
#print axioms CriticalFK.P1686.straddle
