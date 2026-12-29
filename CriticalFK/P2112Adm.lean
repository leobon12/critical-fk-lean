import CriticalFK.P2112Lay
import CriticalFK.P2112Free

/-! P2112, part 5: **the finite lemma** `Pair.admissible`: the pieces of y are laid out without gaps and overlaps (`P1983.Lay`), so the chart of y is admissible if its list is `Free`. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal NNReal BigOperators
namespace CriticalFK.P2112
open I01 S03 P873 P865 P1995
open P1302 (callers childStep)
open P1598 (rq pc pc_request pc_get pc_mem mem_pc)
open P2070 (form_get form_symm form_address)

variable {c c' : FiniteChartCode} {P P' : ℝ} {m m' : MosaicMarks} {x y : PalmSample}

theorem ring_or {r : MosaicRequest} (h : r.isJump = true) : isRing r = true ∨ ∃ a ε, r = .bridge a ε := by
  cases r <;> first | exact .inl rfl | exact .inr ⟨_, _, rfl⟩ | cases h

theorem ring_of {r : MosaicRequest} (h : r.isChunk = true) (h' : P866.moves r = true) : isRing r = true := by
  cases r <;> first | rfl | (cases h; done) | exact absurd h' Bool.false_ne_true

namespace Pair
variable (Q : Pair c P m x c' P' m' y)
include Q

/-- Two jumps at one step of x are slices of one ring. -/
theorem once_x {i j : ℕ} {r s : MosaicRequest} (hi : (rq c)[i]? = some r) (hj : (rq c)[j]? = some s) (hij : i ≠ j) (hr : r.isJump = true) (hs : s.isJump = true) (ha : r.address = s.address)
    (hf : (pc c x P m i r).first = (pc c x P m j s).first) : isRing r = true ∧ isRing s = true := by
  have A := Q.adm
  obtain ⟨e, h1, -, h2, h3, h4, -, h5⟩ := P1983.jump_of hi hr (Q.jump_x hi hr)
  obtain ⟨e', h1', -, h2', h3', h4', -, h5'⟩ := P1983.jump_of hj hs (Q.jump_x hj hs)
  rw [← ha, ← hf] at h1' h4'
  cases h1.symm.trans h1'
  rcases h5 with ⟨⟨sd, k, hst⟩, hR⟩ | ⟨sd, runs, hst, hR, -⟩ <;> rcases h5' with ⟨⟨sd', k', hst'⟩, hR'⟩ | ⟨sd', runs', hst', hR', -⟩
  · exfalso
    obtain ⟨a, ε, rfl⟩ := (ring_or hr).resolve_left (by rw [hR]; exact Bool.false_ne_true)
    obtain ⟨a', ε', rfl⟩ := (ring_or hs).resolve_left (by rw [hR']; exact Bool.false_ne_true)
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (A.valid i _ hi).2.1
    have e1 := P1983.owned_bridge hz h3
    have e2 := P1983.owned_bridge (h4'.trans (h4.symm.trans hz)) h3'
    obtain ⟨d, hd, -⟩ := P1597.bridge_foot A hi
    exact disjoint_left.1 (A.apart i _ j _ hi hj hij).1 hd (e2.symm ▸ e1 ▸ hd)
  · rw [hst] at hst'; cases hst'
  · rw [hst] at hst'; cases hst'
  · exact ⟨hR, hR'⟩

theorem once_y {i j : ℕ} {r' s' : MosaicRequest} (hi' : (rq c')[i]? = some r') (hj' : (rq c')[j]? = some s') (hij : i ≠ j) (hr : r'.isJump = true) (hs : s'.isJump = true) (ha : r'.address = s'.address)
    (hf : (pc c' y P' m' i r').first = (pc c' y P' m' j s').first) : isRing r' = true ∧ isRing s' = true := by
  obtain ⟨r, hi, h1⟩ := Q.back hi'
  obtain ⟨s, hj, h2⟩ := Q.back hj'
  rw [P2070.SR.jump h1] at hr
  rw [P2070.SR.jump h2] at hs
  have ha := (Q.addr hi hi' hj hj').1 ha
  obtain ⟨h3, h4⟩ := Q.once_x hi hj hij hr hs ha ((Q.first_eq hi hi' hj hj' (jump_moves hr) (jump_moves hs) ha).2 hf)
  exact ⟨Q.step_y hi hi' h3, Q.step_y hj hj' h4⟩

/-- Slices of one ring of y do not meet. -/
theorem apart_y {i j : ℕ} {r s r' s' : MosaicRequest} (hi : (rq c)[i]? = some r) (hj : (rq c)[j]? = some s) (hi' : (rq c')[i]? = some r') (hj' : (rq c')[j]? = some s') (hij : i ≠ j) (M : Mates c P m x i j r s) :
    (pc c' y P' m' i r').outerStop ≤ (pc c' y P' m' j s').outerStart ∨ (pc c' y P' m' j s').outerStop ≤ (pc c' y P' m' i r').outerStart :=
  (Q.apart_x hi hj hij M).imp (Q.slice_le hi hi' hj hj' M).2.1.1 (Q.slice_le hj hj' hi hi' ⟨M.chunk', M.chunk, M.moves.symm, M.address.symm, M.first.symm⟩).2.1.1

theorem sep_y {i j : ℕ} {r' s' : MosaicRequest} (hi' : (rq c')[i]? = some r') (hj' : (rq c')[j]? = some s') (hij : i ≠ j) :
    (pc c' y P' m' i r').Separate (pc c' y P' m' j s') := by
  obtain ⟨r, hi, h1⟩ := Q.back hi'
  obtain ⟨s, hj, h2⟩ := Q.back hj'
  have hS := Q.adm.separate i r j s hi hj hij
  have ad := Q.addr hi hi' hj hj'
  have o1 := fun a b c => Q.ord hi hi' hj hj' a b c
  have o2 := fun a b c => Q.ord hj hj' hi hi' a b c
  have hjj : r.isJump = true → s.isJump = true → r.address = s.address → (pc c x P m i r).first = (pc c x P m j s).first →
      ((pc c' y P' m' i r').outerStop ≤ (pc c' y P' m' j s').outerStart ∨ (pc c' y P' m' j s').outerStop ≤ (pc c' y P' m' i r').outerStart) := by
    intro hr hs ha hf
    obtain ⟨h3, h4⟩ := Q.once_x hi hj hij hr hs ha hf
    exact Q.apart_y hi hj hi' hj' hij ⟨(ring_moves h3).2, (ring_moves h4).2, by rw [(ring_moves h3).1, (ring_moves h4).1], ha, hf⟩
  have hcc : (∃ t u, r = .central t u) → (∃ t u, s = .central t u) →
      ((pc c' y P' m' i r').outerStop ≤ (pc c' y P' m' j s').outerStart ∨ (pc c' y P' m' j s').outerStop ≤ (pc c' y P' m' i r').outerStart) := by
    rintro ⟨t, u, rfl⟩ ⟨t', u', rfl⟩
    exact Q.apart_y hi hj hi' hj' hij ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hfe := fun a b c => Q.first_eq hi hi' hj hj' a b c
  have hS : (pc c x P m i r).Separate (pc c x P m j s) := hS
  generalize hp : pc c x P m i r = p at hS hjj hcc o1 o2 hfe
  generalize hq : pc c x P m j s = q at hS hjj hcc o1 o2 hfe
  generalize hp' : pc c' y P' m' i r' = p' at hjj hcc o1 o2 hfe ⊢
  generalize hq' : pc c' y P' m' j s' = q' at hjj hcc o1 o2 hfe ⊢
  have r1 : p.request = r := hp ▸ pc_request i r
  have r2 : q.request = s := hq ▸ pc_request j s
  have r3 : p'.request = r' := hp' ▸ pc_request i r'
  have r4 : q'.request = s' := hq' ▸ pc_request j s'
  unfold MosaicPiece.Separate at hS ⊢
  rw [r1, r2] at hS
  rw [r3, r4]
  clear hp hq hp' hq' r1 r2 r3 r4 hi hj hi' hj'
  cases r <;> cases r' <;> (first | exact h1.elim | skip) <;> cases s <;> cases s' <;>
    first
    | exact h2.elim
    | trivial
    | exact hcc ⟨_, _, rfl⟩ ⟨_, _, rfl⟩
    | exact fun ha => hS (ad.1 ha)
    | exact fun ha => (o1 rfl rfl (ad.1 ha.symm).symm).2.2.1.1 (hS (ad.1 ha.symm).symm)
    | exact fun ha => (o1 rfl rfl (ad.1 ha)).2.2.1.1 (hS (ad.1 ha))
    | exact fun ha => (o2 rfl rfl (ad.1 ha.symm).symm).2.2.1.1 (hS (ad.1 ha.symm).symm)
    | exact fun ha => (o2 rfl rfl (ad.1 ha.symm).symm).2.2.1.1 (hS (ad.1 ha.symm))
    | exact fun ha => (o2 rfl rfl (ad.1 ha).symm).2.2.1.1 (hS (ad.1 ha).symm)
    | exact fun ha => (o2 rfl rfl (ad.1 ha).symm).2.2.1.1 (hS (ad.1 ha))
    | (intro ha
       have ha := ad.1 ha
       rcases hS ha with h | h | ⟨h1, h2, h3, h4⟩
       · exact .inl ((o1 rfl rfl ha).2.2.1.1 h)
       · exact .inr (.inl ((o2 rfl rfl ha.symm).2.2.1.1 h))
       · exact .inr (.inr ⟨h1, h2, (hfe rfl rfl ha).1 h3, hjj h1 h2 ha h3⟩))

theorem nogap_y : P1300.NoGap (finiteMosaicPieces y P' c'.key.requests m') := by
  intro p hp h0
  obtain ⟨i, r', hi', rfl, -⟩ := mem_pc hp
  obtain ⟨r, hi, h1⟩ := Q.back hi'
  have hm : P866.moves r = true := by
    cases r <;> first | rfl | (cases r' <;> first | exact h1.elim | exact absurd h0 (lt_irrefl _))
  obtain ⟨q, hq, h2, h3, h4⟩ := Q.st.nogap _ (pc_mem hi) (Nat.pos_of_ne_zero fun h => h0.ne' ((Q.first_zero hi hi' hm).1 h))
  obtain ⟨j, s, hj, rfl, -⟩ := mem_pc hq
  rw [pc_request, pc_request] at h2
  rw [pc_request] at h3
  obtain ⟨s', hj', h5, -⟩ := form_get Q.form hj
  refine ⟨_, pc_mem hj', by rw [pc_request, pc_request]; exact (Q.addr hj hj' hi hi').2 h2, by rw [pc_request, P2070.SR.sweep h5, P2070.SR.jump h5]; exact h3, ?_⟩
  exact (Q.last_first hj hj' hi hi' (h3.elim sweep_moves jump_moves) hm h2).1 h4

theorem kid_y {a' : S12.Address} {s' : ℕ} (h : child a' s' ∈ callers c') : ∃ a s j n t t', Kids c c' a s a' s' j n t t' ∧ ∃ i r r', (rq c)[i]? = some r ∧ (rq c')[i]? = some r' ∧ r.isJump = true ∧ r.address = a ∧
    childStep x (child a s) = some (pc c x P m i r).first ∧ childStep y (child a' s') = some (pc c' y P' m' i r').first := by
  obtain ⟨a, s, j, n, t', t, K⟩ := Q.names.symm.kids h
  have K := K.symm
  obtain ⟨i, r, hi, hr, ha, h1⟩ := Q.kid_x K.mem
  obtain ⟨r', hi', -⟩ := form_get Q.form hi
  exact ⟨a, s, j, n, t, t', K, i, r, r', hi, hi', hr, ha, h1, (Q.born K hi hi' (jump_moves hr) ha).1 h1⟩

/-- **The pieces of y lie without gaps and overlaps.** -/
theorem lay : P1983.Lay c' P' m' y where
  valid := fun i r' hi' => by
    obtain ⟨r, hi, -⟩ := Q.back hi'
    exact Q.valid_y hi hi'
  sep := fun i r' j s' hi' hj' hij => Q.sep_y hi' hj' hij
  live := Q.live
  blue := Q.blue
  nil := Q.nil_y
  red := Q.names.root_mem Q.redx
  term := fun a' ha' => by
    obtain ⟨i, r', n, hi', hn, he, h0⟩ := mem_take ha'
    obtain ⟨r, hi, h1⟩ := Q.back hi'
    have hl := (Q.form.form i r r' hi hi').2.2
    have ha := take_mem hi (n := n) (h0.imp_right (mt (Q.root i r r' hi hi').1)) (hl ▸ hn)
    obtain ⟨t, ht⟩ := Q.st.closed.1 _ ha
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 ht
    have hj : (rq c)[j]? = some _ := hj
    obtain ⟨s', hj', h2, -, h3⟩ := form_get Q.form hj
    cases s' with
    | terminal b t' =>
      refine ⟨j, t', ?_⟩
      have h4 := (Q.form.names j i _ r _ r' hj hi hj' hi' _ le_rfl n (hl ▸ hn)).2 (by rw [List.take_length]; rfl)
      rw [← h3, List.take_length, ← he] at h4
      have h4 : b = a' := h4
      rw [← h4]; exact hj'
    | _ => exact h2.elim
  kid := fun a' s' h => by
    obtain ⟨a, s, j, n, t, t', K, i, r, r', hi, hi', hr, ha, -, h2⟩ := Q.kid_y h
    exact ⟨i, r', hi', by rw [P2070.SR.jump (Q.form.form i r r' hi hi').1]; exact hr, (K.address Q.form hi hi').2 ha, h2⟩
  inj := fun a' s' q' h h' he => by
    obtain ⟨a, s, j, n, t, t', K, i, r, r', hi, hi', hr, ha, h1, h2⟩ := Q.kid_y h
    obtain ⟨b, q, k, l, u, u', M, i₂, r₂, r₂', hj, hj', hs, hb, h3, h4⟩ := Q.kid_y h'
    rw [h2, h4] at he
    have hab : r.address = r₂.address := (Q.addr hi hi' hj hj').1 (((K.address Q.form hi hi').2 ha).trans ((M.address Q.form hj hj').2 hb).symm)
    have h5 := (Q.first_eq hi hi' hj hj' (jump_moves hr) (jump_moves hs) hab).2 (Option.some.inj he)
    have h6 := Q.inj_x K.mem M.mem (ha.symm.trans (hab.trans hb)) (by rw [h1, h3, h5])
    exact child_inj ((K.same M Q.form).2 h6)
  closed := fun i r' hi' hr' => by
    obtain ⟨r, hi, h1⟩ := Q.back hi'
    have hr : r.isJump = true := by rw [← P2070.SR.jump h1]; exact hr'
    obtain ⟨s, h2, h3⟩ := Q.closed_x hi hr
    obtain ⟨a', s', j, n, t, t', K⟩ := Q.names.kids h2
    have ha := (K.address Q.form hi hi').2 rfl
    refine ⟨s', ?_, ?_⟩
    · rw [ha]; exact K.mem'
    · rw [ha]; exact (Q.born K hi hi' (jump_moves hr) rfl).1 h3
  once := fun i r' j s' hi' hj' hij hr hs ha hf => Q.once_y hi' hj' hij hr hs ha hf
  nogap := Q.nogap_y
  ring := fun i r' hi' hR e he s runs hs o ho => by
    obtain ⟨r, hi, h1⟩ := Q.back hi'
    have hC : r.isChunk = true := by rw [← P2070.SR.chunk h1]; exact (ring_moves hR).2
    obtain ⟨e', s₁, runs', h2, -, h3, h4⟩ := ring_face hi' hR (Q.jump_y hi hi' (by rw [← P2070.SR.jump h1]; exact (ring_jump hR).1))
    cases he.symm.trans h2
    cases hs.symm.trans h3
    obtain ⟨j, s', hj', M, h5, h6⟩ := Q.full_y hi hi' hC o (h4.symm ▸ ho)
    exact ⟨j, s', hj', ring_of M.chunk' (M.moves ▸ (ring_moves hR).1), M.address.symm, M.first.symm, h5, h6⟩
  central := fun o ho => by
    obtain ⟨i, t, u, t', u', hi, hi'⟩ := Q.some_central
    obtain ⟨j, s', hj', M, h5, h6⟩ := Q.full_y hi hi' rfl o (by rw [ring_central]; exact ho)
    rcases chunk_cases M.chunk' with h | ⟨v, w, rfl⟩
    · exact absurd (M.moves.trans (ring_moves h).1) Bool.false_ne_true
    · exact ⟨j, v, w, hj', h5, h6⟩

theorem reuse_y (hF : Free (mosaicRequests c'.key.requests)) : (finiteMosaic y P' c'.key.requests m').NoTerminalReuse := by
  refine reuse_tag.2 fun i j r' s' hi' hj' hij ht => ?_
  have hi' : (rq c')[i]? = some r' := hi'
  have hj' : (rq c')[j]? = some s' := hj'
  obtain ⟨r, hi, h1⟩ := Q.back hi'
  obtain ⟨s, hj, h2⟩ := Q.back hj'
  have h0 := reuse_tag.1 Q.st.real.1.2.2.2.2.2.2.1 i j r s hi hj hij
  have ad := Q.addr hi hi' hj hj'
  cases r' with
  | terminal a' t' =>
    cases r <;> first | exact h1.elim | skip
    have h0 := h0 rfl
    cases s' <;> cases s <;> first
      | exact h2.elim
      | exact fun h => hF i j a' t' _ hi' hj' rfl hij h
      | exact fun h => h0 (congrArg Encodable.encode (ad.1 (Encodable.encode_injective h)))
  | _ => cases ht

/-- Coordinates of two requests of one kind. -/
theorem keys_y : (mosaicSchema (rq c')).first.Nodup := by
  have hx : (mosaicSchema (rq c)).first.Nodup := Q.st.real.1.2.2.2.2.2.2.2.1
  change ((rq c).zipIdx.flatMap fun e => requestCoordinates (rq c) e.2 e.1).Nodup at hx
  change ((rq c').zipIdx.flatMap fun e => requestCoordinates (rq c') e.2 e.1).Nodup
  obtain ⟨-, hx⟩ := List.nodup_flatMap.1 hx
  refine List.nodup_flatMap.2 ⟨fun e _ => coordinates_nodup (rq c') e.2 e.1, ?_⟩
  rw [List.pairwise_iff_getElem] at hx ⊢
  intro i j hi hj hij
  have hl := Q.form.length
  have hi1 : i < (rq c').length := by simpa using hi
  have hj1 : j < (rq c').length := by simpa using hj
  have hi2 : i < (rq c).length := hl ▸ hi1
  have hj2 : j < (rq c).length := hl ▸ hj1
  have hx := hx i j (by simpa using hi2) (by simpa using hj2) hij
  simp only [Function.onFun, List.getElem_zipIdx, zero_add] at hx ⊢
  have gi := List.getElem?_eq_getElem hi1
  have gj := List.getElem?_eq_getElem hj1
  have fi := List.getElem?_eq_getElem hi2
  have fj := List.getElem?_eq_getElem hj2
  have h1 := (Q.form.form i _ _ fi gi).1
  have h2 := (Q.form.form j _ _ fj gj).1
  have ad := Q.addr fi gi fj gj
  have hc := rank_lt MosaicRequest.isChunk (rq c') hij gi
  have hs := rank_lt MosaicRequest.isSweep (rq c') hij gi
  generalize (rq c')[i] = r' at *
  generalize (rq c')[j] = s' at *
  generalize (rq c)[i] = r at *
  generalize (rq c)[j] = s at *
  rw [List.disjoint_left] at hx ⊢
  intro k hk hk'
  cases r' <;> cases s' <;> simp only [requestCoordinates, List.mem_cons, List.not_mem_nil, or_false] at hk hk' <;> first
    | exact hk
    | exact hk'
    | (subst hk; cases hk'; done)
    | (rcases hk with rfl | rfl <;> cases hk'; done)
    | (rcases hk with rfl | rfl <;> rcases hk' with h | h <;> cases h)
    | (rcases hk' with rfl | rfl <;> cases hk; done)
    | (subst hk; simp only [S12.CoordinateKey.outer.injEq, chunkRank] at hk'; exact absurd hk' (hc rfl).ne)
    | (subst hk; simp only [S12.CoordinateKey.bridge.injEq] at hk'; omega)
    | (rcases hk with rfl | rfl <;> rcases hk' with h | h <;> simp only [S12.CoordinateKey.sweepLeft.injEq, S12.CoordinateKey.sweepRight.injEq, reduceCtorEq, sweepRank] at h <;> exact absurd h (hs rfl).ne)
    | skip
  -- two requests of fresh sources
  cases r <;> first | exact h1.elim | skip
  cases s <;> first | exact h2.elim | skip
  subst hk
  simp only [S12.CoordinateKey.freshMark.injEq, and_true] at hk'
  have h3 := ad.1 (Encodable.encode_injective hk')
  simp only [MosaicRequest.address] at h3
  subst h3
  exact hx (List.mem_singleton_self _) (List.mem_singleton_self _)

/-- **THE FINITE LEMMA.** -/
theorem admissible (hF : Free (mosaicRequests c'.key.requests)) : finiteMosaicAdmissible y P' c'.key.requests m' := by
  have L := Q.lay
  refine ⟨Q.shape, fun p hp => ?_, P1983.pairwise_pc L.sep, ?_, P1983.interior_y Q.scale L.valid, mosaic_ordered _ _ _ _, Q.reuse_y hF, Q.keys_y, ⟨?_, ?_, ?_⟩, ?_⟩
  · obtain ⟨i, r, hi, rfl, -⟩ := mem_pc hp
    exact L.valid i r hi
  · refine eq_univ_of_forall fun q => ?_
    have hq : q ∈ P1983.Region c' P' m' y := L.cover ▸ mem_univ q
    obtain ⟨i, r, hi, hq⟩ := hq
    exact mem_iUnion₂.2 ⟨_, pc_mem hi, hq⟩
  · exact P1983.pairwise_pc fun i r j s hi hj hij => (apart_of_stuff (L.apart hi hj hij)).1
  · intro p hp a t hr
    obtain ⟨i, r, hi, rfl, h⟩ := mem_pc hp
    obtain rfl := h.symm.trans hr
    exact L.alive hi
  · exact P1983.pairwise_pc fun i r j s hi hj hij => (apart_of_stuff (L.apart hi hj hij)).2
  · intro r hr s hs i _ j _ d e hd he hk
    by_contra hne
    exact L.keys (P1983.prefix_mem L.nil hr i) (P1983.prefix_mem L.nil hs j) hne d e hd he hk

end Pair
end CriticalFK.P2112
#print axioms CriticalFK.P2112.Pair.admissible
