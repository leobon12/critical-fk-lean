import CriticalFK.P1686Count
import CriticalFK.P865Affine
import CriticalFK.P1374

/-! P1689: a slot above the least length of a side over a sweep was made by a ring of this sweep. Its weight 1 gives the
coordinate of this side of the sweep: every other coordinate of at most its rank does not see it. No probability. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1689
open I01 S03 P872 P873 P865 P1343 P875 P1686
open P880 (chunkSlots)

section step
variable {k : ℕ} {y : FiniteSample k} {z : PeelState (ST1.representative y.1.1)} {e : PeelEvent (ST1.representative y.1.1)}

/-- One step keeps a slot of a side at its place, or the slot is new. -/
theorem step_side (h : IsPeelEvent y z e) {s : F14.Side} {i v : ℕ} (hv : (e.after.frame.sideList s)[i]? = some v) :
    (z.frame.sideList s)[i]? = some v ∨ v ∉ z.disk.boundary := by
  obtain ⟨-, -, ha, -, hn⟩ := h
  have hr : ∀ (s' : F14.Side) (xs : List ℕ) (a : ℕ), e.after.frame = z.frame.replace s' xs a →
      (∀ i v : ℕ, xs[i]? = some v → (z.frame.sideList s')[i]? = some v ∨ v ∉ z.disk.boundary) →
      (z.frame.sideList s)[i]? = some v ∨ v ∉ z.disk.boundary := by
    intro s' xs a hf hx
    rw [hf] at hv
    cases s' <;> cases s
    · exact hx i v hv
    · exact .inl hv
    · exact .inl hv
    · exact hx i v hv
  have pre : ∀ (l : List ℕ) (n i v : ℕ), (l.take n)[i]? = some v → l[i]? = some v := by
    intro l n i v h
    obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 h
    rw [List.length_take] at h1
    rw [← h, List.getElem?_take_of_lt (by omega)]
  cases hi : e.instruction with
  | bridge s' j paired =>
    rw [hi] at ha
    change S08.bridgeSlots z.frame s' j paired = some e.after.frame at ha
    rw [P160.bridge_eq] at ha
    split_ifs at ha with h1 h2
    simp only [Option.bind_eq_some_iff] at ha
    obtain ⟨d, -, a, -, ha⟩ := ha
    split_ifs at ha with h3
    exact hr s' _ a (Option.some.inj ha).symm fun i v h => .inl (pre _ _ i v h)
  | face s' degree replacement coincide =>
    rw [hi] at ha hn
    have hnew : ∀ v ∈ replacement, v ∉ z.disk.boundary := by
      cases hs : e.step with
      | bridge => rw [hs] at hn; exact hn.elim
      | face => rw [hs] at hn; exact fun v hv => (hn.2.2.2.1 v hv).2
    change S08.faceSlots z.frame s' degree replacement coincide = some e.after.frame at ha
    rw [P160.face_eq] at ha
    split_ifs at ha with h1 h2 h3 h4
    · simp only [Option.bind_eq_some_iff] at ha
      obtain ⟨a, -, ha⟩ := ha
      split_ifs at ha with h5
      exact hr s' _ a (Option.some.inj ha).symm fun i v h => .inl (pre _ _ i v (by rwa [List.dropLast_eq_take] at h))
    · simp only [Option.bind_eq_some_iff] at ha
      obtain ⟨a, -, ha⟩ := ha
      refine hr s' _ a (Option.some.inj ha).symm fun i v h => ?_
      rcases Nat.lt_or_ge i (z.frame.sideList s').length with h6 | h6
      · rw [List.getElem?_append_left h6] at h; exact .inl h
      · rw [List.getElem?_append_right h6] at h
        exact .inr (hnew v (List.mem_of_mem_dropLast (List.mem_of_getElem? h)))
end step

variable {x : PalmSample} {P : ℝ} {m : MosaicMarks} {c : FiniteChartCode}

/-- **A slot above an earlier length of its side was made in between.** -/
theorem born {n : S12.Address} {d} (hc : mosaicCaller x n = some d) {l r : ℕ} (hlr : l ≤ r) {y w} (hy : mosaicState x n l = some y)
    (hw : mosaicState x n r = some w) {s : F14.Side} {i v : ℕ} (hv : (w.frame.sideList s)[i]? = some v)
    (hi : (y.frame.sideList s).length ≤ i) : ∃ t, l ≤ t ∧ t < r ∧ RingLabel x n t v := by
  induction r generalizing w with
  | zero =>
    obtain rfl : l = 0 := by omega
    cases hy.symm.trans hw
    have := (List.getElem?_eq_some_iff.1 hv).1
    omega
  | succ r ih =>
    rcases Nat.lt_or_ge r l with h | h
    · obtain rfl : l = r + 1 := by omega
      cases hy.symm.trans hw
      have := (List.getElem?_eq_some_iff.1 hv).1
      omega
    · have hw' := hw
      rw [P874.requestState_eq hc] at hw'
      simp only [P874.stateAt, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel] at hw'
      obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp hw'
      obtain ⟨u, hu, hpe, -, hs, -⟩ := step_data hc he
      rcases step_side hpe hv with h1 | h1
      · obtain ⟨t, h2, h3, h4⟩ := ih h hu h1
        exact ⟨t, h2, by omega, h4⟩
      · refine ⟨r, h, by omega, u, e, hu, he, ?_⟩
        have hb : v ∈ e.after.disk.boundary :=
          P1312.frame_boundary hc hw (P874.valid_pos hpe.2.1) (.inr (.inr ⟨s, List.mem_of_getElem? hv⟩))
        obtain ⟨b, -, hbv⟩ := P1312.mem_boundary.1 hb
        refine ⟨⟨_, hs.after ⟨b, rfl⟩, hbv⟩, h1, fun q hq hqv => ?_, fun _ _ _ => hb⟩
        obtain rfl := P656.sideNumber_injective (hqv.trans hbv.symm)
        exact (Set.disjoint_left.1 hs.disj hq ⟨b, rfl⟩).elim

/-- The key of one side of a sweep. -/
def sweepKey : F14.Side → ℕ → S12.CoordinateKey
  | .left, j => .sweepLeft j
  | .right, j => .sweepRight j

theorem count_key (h : ℕ) (s : F14.Side) (j : ℕ) : keyCount h x P m (sweepKey s j) = sideCount h x P m s j := by cases s <;> rfl

/-- Every key which is no mark occurs once. -/
theorem key_once (hx : c.Realized x P m) {i l : Fin c.key.schema.first.length} {κ : S12.CoordinateKey} (hκ : ∀ b j, κ ≠ .freshMark b j)
    (hi : c.key.schema.first[i] = κ) (hl : c.key.schema.first[l] = κ) : l = i := by
  have h0 := hx.1.2.2.2.2.2.2.2.1
  set A := (mosaicSchema (mosaicRequests c.key.requests)).first.filter (fun a => match a with | .freshMark _ _ => false | _ => true)
  have hA : A.Nodup := h0.filter _
  have key : ∀ k : Fin c.key.schema.first.length, c.key.schema.first[k] = κ → A[k.val]? = some κ := by
    intro k hk
    have h1 : (A ++ c.key.marks.map (fun a => S12.CoordinateKey.freshMark (Encodable.encode a.1) a.2))[k.val]? = some κ := by
      change c.key.schema.first[k.val]? = some κ
      rw [List.getElem?_eq_getElem k.isLt]; exact congrArg some hk
    rcases Nat.lt_or_ge k.val A.length with h | h
    · rwa [List.getElem?_append_left h] at h1
    · rw [List.getElem?_append_right h] at h1
      obtain ⟨b, -, hb⟩ := List.mem_map.1 (List.mem_of_getElem? h1)
      exact absurd hb.symm (hκ _ _)
  have h1 := key i hi
  have h2 := key l hl
  exact Fin.ext ((hA.getElem?_inj (List.getElem?_eq_some_iff.1 h2).1).1 (h2.trans h1.symm))

/-- The request behind the key of a sweep. -/
theorem key_sweep {s : F14.Side} {j : ℕ} (hk : sweepKey s j ∈ c.key.schema.first) : ∃ i a t u,
    (mosaicRequests c.key.requests)[i]? = some (.sweep a t u) ∧ j = sweepRank (mosaicRequests c.key.requests) i := by
  rcases List.mem_append.1 hk with h | h
  · obtain ⟨⟨q, l⟩, hq, hq'⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
    rw [List.mem_zipIdx_iff_getElem?] at hq
    cases q with
    | sweep a t u =>
      refine ⟨l, a, t, u, hq, ?_⟩
      cases s <;> simpa [requestCoordinates, sweepKey] using hq'
    | _ => cases s <;> simp [requestCoordinates, sweepKey] at hq'
  · obtain ⟨b, -, hb⟩ := List.mem_map.1 h
    cases s <;> cases hb

/-- What a valid sweep reads. -/
theorem sweep_data {q : MosaicRequests} {i : ℕ} {a : S12.Address} {t u : MosaicTime}
    (hv : (readMosaicPiece x P q m i (.sweep a t u)).Valid P q m) : ∃ d z w, mosaicCaller x a = some d ∧
      mosaicState x a (requestStep x P q m a t) = some z ∧ mosaicState x a (requestStep x P q m a u) = some w ∧
      (readMosaicPiece x P q m i (.sweep a t u)).before = some z ∧ (readMosaicPiece x P q m i (.sweep a t u)).after = some w ∧
      requestStep x P q m a t < requestStep x P q m a u ∧ w.Valid := by
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hv.2.1
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hv.2.2.1
  have hlt : requestStep x P q m a t < requestStep x P q m a u := hv.2.2.2.2.2.1
  have s2 : mosaicState x a (requestStep x P q m a u) = some w := hw
  obtain ⟨d, hd⟩ := P1118.caller_of_state s2
  exact ⟨d, z, w, hd, hz, hw, hz, hw, hlt, state_valid hd s2 (.inl (by omega))⟩

/-- A slot of a ring is on no designated slice of another step. -/
theorem off_rings (hx : c.Realized x P m) {n : S12.Address} (hn : Occurs (mosaicRequests c.key.requests) n) {d}
    (hd : mosaicCaller x n = some d) {t v : ℕ} (hr : RingLabel x n t v)
    (hfar : ∀ i r, (mosaicRequests c.key.requests)[i]? = some r → isRing r = true → r.address = n →
      (readMosaicPiece x P (mosaicRequests c.key.requests) m i r).first ≠ t) (o : Bool) (j : ℕ) :
    ringCount c.key.requests x P m o j (Finsupp.single v 1) = 0 := by
  have A := fine_of hx.1
  have U := unique_of hx.1
  unfold ringCount
  cases hp : pieceWithChunk (finiteMosaicPieces x P c.key.requests m) j with
  | none => rfl
  | some p =>
    refine total_none fun h0 => ?_
    have h : v ∈ chunkSlots p o := h0
    clear h0
    obtain ⟨i, r, hi, hc, rfl⟩ := chunk_piece hp
    have hv := A.valid i r hi
    obtain ⟨pair, hpair⟩ := cut_exists hv hc
    rcases isChunk_cases hc with hr' | ⟨t', u', rfl⟩
    · obtain ⟨d', -, -, -, -, -, hd', -⟩ := ring_data hr' hv
      refine ring_clash U hn (occurs_of hi (ring_jump hr').2) hd hd' ?_ hr (chunk_label hr' hv h)
      intro he
      obtain ⟨h1, h2⟩ := Prod.mk.inj he
      exact hfar i r hi hr' h1.symm h2.symm
    · obtain ⟨j', -, hj'⟩ := P1343.mem_slots.1 (chunkSlots_eq _ _ ▸ h)
      have h3 := (central_tidy hpair).2.2 j' v hj'
      refine central_clash hpair hd hr ?_
      cases ho : (centralPanel x).outerBase j'
      · exact .inr (h3.2 ho)
      · exact .inl (h3.1 ho)

theorem jump_le {q : MosaicRequests} (i : ℕ) (r : MosaicRequest) : (readMosaicPiece x P q m i r).first ≤ (readMosaicPiece x P q m i r).last ∨
    r.isJump = false := by
  cases r <;> simp only [MosaicRequest.isJump, or_true] <;> left <;> unfold readMosaicPiece <;> dsimp only <;> split <;> simp

/-- **The weight of one side of a sweep.** -/
theorem straddle (hx : c.Realized x P m) {i : Fin c.key.schema.first.length} {s : F14.Side} {j i0 : ℕ} {a : S12.Address} {t u : MosaicTime}
    (hi : c.key.schema.first[i] = sweepKey s j) (h0 : (mosaicRequests c.key.requests)[i0]? = some (.sweep a t u))
    (hj : j = sweepRank (mosaicRequests c.key.requests) i0) {l v : ℕ}
    (hl : requestStep x P (mosaicRequests c.key.requests) m a t ≤ l) (hr : l < requestStep x P (mosaicRequests c.key.requests) m a u)
    (hring : RingLabel x a l v) {w} (hw : mosaicState x a (requestStep x P (mosaicRequests c.key.requests) m a u) = some w)
    (hv : v ∈ w.frame.sideList s) (hT : ¬ P1630.Taboo c x P m v) :
    ∃ w ∈ P1630.even c x P m, coordinateCount c x P m w i = 1 ∧ ∀ l : Fin c.key.schema.first.length, l ≠ i →
      birthRank c.key.requests x P m c.key.schema.first[l] ≤ birthRank c.key.requests x P m c.key.schema.first[i] →
        coordinateCount c x P m w l = 0 := by
  have A := fine_of hx.1
  have U := unique_of hx.1
  obtain ⟨d, z, w', hd, hz, hw', hb, ha, hlt, hval⟩ := sweep_data (A.valid i0 _ h0)
  cases hw.symm.trans hw'
  have hn : Occurs (mosaicRequests c.key.requests) a := occurs_of h0 (by rintro ⟨_, _, h⟩; cases h)
  have hp : pieceWithSweep (finiteMosaicPieces x P c.key.requests m) j = some (readMosaicPiece x P (mosaicRequests c.key.requests) m i0 (.sweep a t u)) := by
    rw [hj]; exact sweep_value h0 rfl
  have hr1 : (readMosaicPiece x P (mosaicRequests c.key.requests) m i0 (.sweep a t u)).last = requestStep x P (mosaicRequests c.key.requests) m a u := rfl
  have hr2 : (readMosaicPiece x P (mosaicRequests c.key.requests) m i0 (.sweep a t u)).first = requestStep x P (mosaicRequests c.key.requests) m a t := rfl
  have hvalz : z.Valid := by
    have := P1374.state_length (x := x) (n := a) (by rw [hw]; rfl)
    exact state_valid hd hz (.inr (by omega))
  have off := off_state U hn (.inl hn) hd hring hz (.inr ⟨rfl, fun _ => hl⟩)
  -- this sweep
  have cnt : ∀ s', sideCount c.key.requests x P m s' j (Finsupp.single v 1) = total (w.frame.sideList s') (Finsupp.single v 1) := by
    intro s'
    unfold sideCount
    simp only [hp]
    rw [hb, ha, Option.map_some, Option.map_some, Option.getD_some, Option.getD_some, LinearMap.sub_apply,
      side_none hd hz hvalz off, sub_zero]
  have own : sideCount c.key.requests x P m s j (Finsupp.single v 1) = 1 := by
    rw [cnt]; exact total_one (state_side ⟨a, _, hw⟩ s) hv
  have cross : ∀ s', s' ≠ s → sideCount c.key.requests x P m s' j (Finsupp.single v 1) = 0 := by
    intro s' hs
    rw [cnt]
    refine total_none fun h => hs ?_
    obtain ⟨m1, h1⟩ := List.mem_iff_getElem?.1 h
    obtain ⟨m2, h2⟩ := List.mem_iff_getElem?.1 hv
    exact (P1230.sides_disjoint hval.2.1 h1 h2).1
  -- pieces of the same caller do not meet the sweep
  have apart : ∀ i' r, (mosaicRequests c.key.requests)[i']? = some r → r.isJump = true ∨ (r.isSweep = true ∧ i' ≠ i0) → r.address = a →
      (readMosaicPiece x P (mosaicRequests c.key.requests) m i' r).last ≤ requestStep x P (mosaicRequests c.key.requests) m a t ∨
        requestStep x P (mosaicRequests c.key.requests) m a u ≤ (readMosaicPiece x P (mosaicRequests c.key.requests) m i' r).first := by
    intro i' r hi' hk ha'
    have hne : i0 ≠ i' := by
      rintro rfl
      cases h0.symm.trans hi'
      rcases hk with h | h
      · cases h
      · exact h.2 rfl
    have hS := A.separate i0 _ i' r h0 hi' hne
    unfold MosaicPiece.Separate at hS
    rw [request_eq, request_eq] at hS
    cases r <;> simp only [MosaicRequest.isJump, MosaicRequest.isSweep, Bool.false_eq_true, false_and, or_false, false_or] at hk <;>
      (rcases hS ha'.symm with h | h | h
       · exact .inr h
       · exact .inl h
       · exact absurd h.1 (by simp [MosaicRequest.isJump]))
  have rings : ∀ o j', ringCount c.key.requests x P m o j' (Finsupp.single v 1) = 0 := by
    refine off_rings hx hn hd hring fun i' r hi' hr' ha' hf => ?_
    obtain ⟨-, l', -, -, -, -, -, -, -, -, e1, e2, -⟩ := ring_data hr' (A.valid i' r hi')
    rcases apart i' r hi' (.inl (ring_jump hr').1) ha' with h | h <;> omega
  refine ⟨Finsupp.single v 1, ⟨fun t ht => ?_, fun j' _ => by rw [rings, rings]⟩, ?_, fun l' hl' hle => ?_⟩
  · have h1 : v ≠ t := fun h => hT (h ▸ ht)
    simp [h1]
  · change keyCount c.key.requests x P m c.key.schema.first[i] _ = 1
    rw [hi, count_key]; exact own
  · change keyCount c.key.requests x P m c.key.schema.first[l'] _ = 0
    have hmem : c.key.schema.first[l'] ∈ c.key.schema.first := List.getElem_mem l'.isLt
    have hne : c.key.schema.first[l'] ≠ sweepKey s j := fun h =>
      hl' (key_once hx (by intro b j; cases s <;> simp [sweepKey]) hi h)
    have hrank : birthRank c.key.requests x P m c.key.schema.first[i] = toLex (a.length + 1, 2 * requestStep x P (mosaicRequests c.key.requests) m a u) := by
      rw [hi]
      cases s <;> simp only [sweepKey, birthRank, hp, Option.map_some, Option.getD_some, request_eq, MosaicRequest.address, hr1]
    rw [hrank] at hle
    by_cases ho : ∃ j', c.key.schema.first[l'] = .outer j'
    · obtain ⟨j', hj'⟩ := ho
      rw [hj']; exact rings true j'
    push Not at ho
    by_cases hs : ∃ s', c.key.schema.first[l'] = sweepKey s' j
    · obtain ⟨s', hs'⟩ := hs
      rw [hs', count_key]
      exact cross s' fun h => hne (h ▸ hs')
    have early : ∀ {a' l' z'}, Known (mosaicRequests c.key.requests) a' → mosaicState x a' l' = some z' → a'.length ≤ a.length → (a' = a → l' ≤ l) → v ∉ z'.disk.boundary := by
      intro a' l' z' h1 h2 h3 h4
      exact off_state U hn h1 hd hring h2 (h3.lt_or_eq.imp_right fun h => ⟨h, h4⟩)
    generalize hκ : c.key.schema.first[l'] = κ at hmem hle ho hs hne
    have sweep : ∀ s' j', κ = sweepKey s' j' → keyCount c.key.requests x P m κ (Finsupp.single v 1) = 0 := by
      rintro s' j' rfl
      obtain ⟨i', a', t', u', hi', rfl⟩ := key_sweep hmem
      have hii : i' ≠ i0 := by
        rintro rfl
        exact hs ⟨s', by rw [hj]⟩
      obtain ⟨d', z1, z2, hd', hz1, hz2, hb1, ha1, hlt', hv2⟩ := sweep_data (A.valid i' _ hi')
      have hp' : pieceWithSweep (finiteMosaicPieces x P c.key.requests m) (sweepRank (mosaicRequests c.key.requests) i') = some (readMosaicPiece x P (mosaicRequests c.key.requests) m i' (.sweep a' t' u')) :=
        sweep_value hi' rfl
      have hr' : birthRank c.key.requests x P m (sweepKey s' (sweepRank (mosaicRequests c.key.requests) i')) = toLex (a'.length + 1, 2 * requestStep x P (mosaicRequests c.key.requests) m a' u') := by
        cases s' <;> simp only [sweepKey, birthRank, hp', Option.map_some, Option.getD_some, request_eq] <;> rfl
      rw [hr', Prod.Lex.toLex_le_toLex] at hle
      have hlen : a'.length ≤ a.length := by rcases hle with h | h <;> dsimp only at h <;> omega
      have hk' : Known (mosaicRequests c.key.requests) a' := .inl (occurs_of hi' (by rintro ⟨_, _, h⟩; cases h))
      have hstep : a' = a → requestStep x P (mosaicRequests c.key.requests) m a' u' ≤ l := by
        rintro rfl
        rcases apart i' _ hi' (.inr ⟨rfl, hii⟩) rfl with h | h
        · exact le_trans h hl
        · change requestStep x P (mosaicRequests c.key.requests) m a' u ≤ requestStep x P (mosaicRequests c.key.requests) m a' t' at h
          rcases hle with h1 | h1 <;> dsimp only at h1 <;> omega
      have o1 := early hk' hz1 hlen fun h => hlt'.le.trans (hstep h)
      have o2 := early hk' hz2 hlen hstep
      have hv1 : z1.Valid := by
        have := P1374.state_length (x := x) (n := a') (by rw [hz2]; rfl)
        exact state_valid hd' hz1 (.inr (by omega))
      rw [count_key]
      unfold sideCount
      simp only [hp']
      rw [hb1, ha1, Option.map_some, Option.map_some, Option.getD_some, Option.getD_some, LinearMap.sub_apply,
        side_none hd' hz1 hv1 o1, side_none hd' hz2 hv2 o2, sub_self]
    cases κ with
    | outer j => exact absurd rfl (ho j)
    | sweepLeft j => exact sweep .left j rfl
    | sweepRight j => exact sweep .right j rfl
    | bridge i' =>
      obtain ⟨n', a', ε, h1, h2⟩ := P876.bridge_key (c := c) (i := l') (by rw [hκ]; rfl)
      cases hκ.symm.trans h1
      have hv' := A.valid i' _ h2
      obtain ⟨p, z1, e, s1, j1, g1, g2, g3, g4, g5⟩ := P876.bridge_piece h2 hx.1.2.1
      obtain ⟨z2, e2, f1, f2, f3, f4⟩ := jump_before h2 rfl hv'
      have hg : (finiteMosaicPieces x P c.key.requests m)[i']? = some (readMosaicPiece x P (mosaicRequests c.key.requests) m i' (.bridge a' ε)) := by
        rw [pieces_get, pieceAt, h2]; rfl
      cases hg.symm.trans g1
      cases f3.symm.trans g2
      simp only [birthRank, hg, Option.map_some, Option.getD_some, request_eq, MosaicRequest.address, Prod.Lex.toLex_le_toLex] at hle
      have o1 := early (.inl (occurs_of h2 (by rintro ⟨_, _, h⟩; cases h))) f1
        (by simp only [MosaicRequest.address]; rcases hle with h | h <;> omega) fun h => by
          rcases apart i' _ h2 (.inl rfl) h with h3 | h3
          · exact ((jump_le i' _).resolve_right (by simp [MosaicRequest.isJump])).trans (h3.trans hl)
          · have h4 : a'.length = a.length := congrArg List.length h
            rcases hle with h1 | h1 <;> omega
      simp only [keyCount, bridgeCount, hg, Option.bind_some, g3, List.head?_cons, g4]
      exact total_none fun h => o1 (child_sub g5 g4 h)
    | freshMark b j =>
      have hmk : ∃ k ∈ c.key.marks, Encodable.encode k.1 = b ∧ k.2 = j := by
        rcases List.mem_append.1 hmem with h | h
        · have := (List.mem_filter.1 h).2; simp at this
        · obtain ⟨k, hk, h⟩ := List.mem_map.1 h
          cases h; exact ⟨k, hk, rfl, rfl⟩
      obtain ⟨⟨a', j'⟩, hka, rfl, rfl⟩ := hmk
      have hK := mark_known hx hka
      simp only [birthRank, Encodable.encodek, Option.getD_some, Prod.Lex.toLex_le_toLex] at hle
      simp only [keyCount, markCount, Encodable.encodek, Option.getD_some]
      cases hc' : mosaicCaller x a' with
      | none => rfl
      | some d' =>
        obtain ⟨o1, o2⟩ := off_birth U hn hK hd hring hc' (by change a'.length ≤ a.length; rcases hle with h | h <;> omega)
        cases j' with
        | zero => exact total_none fun h => o1 (List.mem_of_mem_take h)
        | succ j' =>
          dsimp only
          cases d'.targetAt x.2.1 j' with
          | none => rfl
          | some t => exact total_none fun h => o2 (List.mem_of_mem_take h)

end CriticalFK.P1689
#print axioms CriticalFK.P1689.straddle
