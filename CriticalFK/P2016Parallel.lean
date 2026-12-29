import CriticalFK.P2016Label

/-! P2016, copy for the `Scene` without `IsProper` of: P2094: **`P1987.Gap7`** (`ReadParallel`): the map y which plays the blueprint of the key k' shows the requests in the order of the chart x. -/
noncomputable section
open Set
open scoped Classical BigOperators
namespace CriticalFK.P2016.T2094
open I01 P1402 P1893 P1987
open P1302 (callers childStep readsTarget stopStep)
open P1751 (requests)
open P1752 (pieceOf durOf outerOf sweepSet isCut ringId ringOf lo_ hi_ len_ mem_ringOf slice_facts ring_apart)
open P1598 (rq pc AtJump)
open P965 (IsCut)
open T2095 (upTo st_x)

variable {c : FiniteChartCode} {P P' : ℝ} {m m' : MosaicMarks} {x y : PalmSample} {k' : RawChartKey c} {B : Blueprint} {W : Views}
  {a b : S12.Address}

/-! ## The order of the cuts -/

theorem width_succ (k : RawChartKey c) {L : List ℕ} {q : ℕ} {j : ℕ} (h : L[q]? = some j) :
    width c k (L.take (q + 1)) = width c k (L.take q) + wide c k j := by
  rw [List.take_add_one, h]
  exact width_snoc k _ j

theorem width_le (k : RawChartKey c) (L : List ℕ) {q q' : ℕ} (h : q ≤ q') : width c k (L.take q) ≤ width c k (L.take q') := by
  induction q' with
  | zero => rw [Nat.le_zero.1 h]
  | succ n ih =>
    rcases h.lt_or_eq with h1 | rfl
    · refine (ih (by omega)).trans ?_
      rcases hn : L[n]? with _ | j
      · rw [List.take_add_one, hn]; simp
      · rw [width_succ k hn]; omega
    · exact le_rfl

theorem width_lt (k : RawChartKey c) {L : List ℕ} (hL : ∀ j ∈ L, 0 < wide c k j) {q q' : ℕ} (hq' : q' ≤ L.length) :
    width c k (L.take q) < width c k (L.take q') ↔ q < q' := by
  have key : ∀ {q q'}, q' ≤ L.length → q < q' → width c k (L.take q) < width c k (L.take q') := by
    intro q q' h1 h2
    have h3 : L[q]? = some L[q] := List.getElem?_eq_getElem (by omega)
    have h4 := width_succ k h3
    have h5 := hL _ (List.mem_of_getElem? h3)
    exact lt_of_lt_of_le (by omega) (width_le k L (q := q + 1) h2)
  refine ⟨fun h => ?_, key hq'⟩
  by_contra hn
  exact absurd h (not_lt.2 (width_le k L (not_lt.1 hn)))

/-- A cut stands before a piece of the list, in x and at the place. -/
theorem cut_row (G : P1921.St c P m x) {L : List ℕ} (R : Row c P m x a (stopStep c x P m a) L) {t : MosaicTime} (ht : IsCut c.key.requests a t) :
    ∃ q ≤ L.length, stp c P m x a t = width c (keyOf c P m x) (L.take q) ∧ ∀ k', placeOf c P m x k' a (stp c P m x a t) = width c k' (L.take q) := by
  have ends : ∀ {i r}, (rq c)[i]? = some r → r.address = a → stp c P m x a (P1983.beg i r) = (pc c x P m i r).first ∧
      stp c P m x a (P1983.en i r) = (pc c x P m i r).last := by
    rintro i r hi rfl
    have h := P1983.ends (w := x) (P := P) (m := m) hi fun hj => by rw [show designatedStep x P _ m r.address i = _ from P1921.piece_desig G hi hj]; rfl
    exact ⟨h.1.symm, h.2.symm⟩
  -- the two ends of a sweep
  have sweep : ∀ {i r}, (rq c)[i]? = some r → r.address = a → r.isSweep = true → ∃ q < L.length,
      ((pc c x P m i r).first = width c (keyOf c P m x) (L.take q) ∧ ∀ k', placeOf c P m x k' a (pc c x P m i r).first = width c k' (L.take q)) ∧
      ((pc c x P m i r).last = width c (keyOf c P m x) (L.take (q + 1)) ∧
        ∀ k', placeOf c P m x k' a (pc c x P m i r).last = width c k' (L.take (q + 1))) := by
    rintro i r hi rfl hs
    obtain ⟨-, h2, h3⟩ := sweep_piece G hi hs
    obtain ⟨q, hq⟩ := List.mem_iff_getElem?.1 (R.sweep i r hi hs rfl h2)
    obtain ⟨h4, h5⟩ := R.first q i r hq hi
    refine ⟨q, (List.getElem?_eq_some_iff.1 hq).1, ⟨h4, h5⟩, ?_, fun k' => ?_⟩
    · rw [width_succ _ hq, ← h4]; exact h3
    · rw [width_succ _ hq, ← h5 k']; exact place_sweep G hi hs k'
  have jump : ∀ {i r}, (rq c)[i]? = some r → r.address = a → r.isJump = true → ∃ q < L.length,
      ((pc c x P m i r).first = width c (keyOf c P m x) (L.take q) ∧ ∀ k', placeOf c P m x k' a (pc c x P m i r).first = width c k' (L.take q)) ∧
      ((pc c x P m i r).last = width c (keyOf c P m x) (L.take (q + 1)) ∧
        ∀ k', placeOf c P m x k' a (pc c x P m i r).last = width c k' (L.take (q + 1))) := by
    rintro i r hi rfl hj
    obtain ⟨-, -, -, h1, h2, -⟩ := G.jump_data hi hj
    have h3 := P1921.piece_desig G hi hj
    obtain ⟨j, hjL, s, g1, g2, g3⟩ := R.jump i _ h3 (by omega)
    obtain ⟨r', _, _, g4, -, g5, g6, -⟩ := P1921.desig_piece G g3
    cases (show some s = some r' from g1.symm.trans g4)
    obtain ⟨q, hq⟩ := List.mem_iff_getElem?.1 hjL
    obtain ⟨h4, h5⟩ := R.first q j s hq g1
    have g6 : (pieceOf c x P m j s).first = (pc c x P m i r).first := g6
    rw [g6] at h4 h5
    have hw : ∀ k', wide c k' j = 1 := fun k' => ite_eq_right fun h => by
      obtain ⟨s', q1, q2⟩ := P1752.mem_sweepSet.1 h
      cases g1.symm.trans q1
      exact not_both g2 q2
    refine ⟨q, (List.getElem?_eq_some_iff.1 hq).1, ⟨h4, h5⟩, ?_, fun k' => ?_⟩
    · rw [width_succ _ hq, ← h4, hw]; exact h1
    · rw [width_succ _ hq, ← h5 k', hw, h1]
      exact place_jump G ⟨i, r, hi, hj, rfl, rfl⟩ k'
  have use : ∀ {t n}, stp c P m x a t = n → (∃ q ≤ L.length, n = width c (keyOf c P m x) (L.take q) ∧ ∀ k', placeOf c P m x k' a n = width c k' (L.take q)) →
      ∃ q ≤ L.length, stp c P m x a t = width c (keyOf c P m x) (L.take q) ∧ ∀ k', placeOf c P m x k' a (stp c P m x a t) = width c k' (L.take q) := by
    rintro t n rfl h; exact h
  cases ht with
  | start => exact ⟨0, Nat.zero_le _, rfl, fun k' => T2093.place_zero G a⟩
  | sweep_first h =>
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 h
    obtain ⟨q, h1, h2, -⟩ := sweep hi rfl rfl
    exact use (ends hi rfl).1 ⟨q, h1.le, h2⟩
  | sweep_last h =>
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 h
    obtain ⟨q, h1, -, h2⟩ := sweep hi rfl rfl
    exact use (ends hi rfl).2 ⟨q + 1, h1, h2⟩
  | stop h =>
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 h
    refine use ((ends hi rfl).1.trans (G.stop_terminal hi).symm) ⟨L.length, le_rfl, ?_⟩
    rw [List.take_length]; exact R.stop
  | @before i r hi hr hj =>
    obtain ⟨q, h1, h2, -⟩ := jump hi hr hj
    refine use ?_ ⟨q, h1.le, h2⟩
    rw [← (ends hi hr).1]; cases r <;> first | rfl | cases hj
  | @after i r hi hr hj =>
    obtain ⟨q, h1, -, h2⟩ := jump hi hr hj
    refine use ?_ ⟨q + 1, h1, h2⟩
    rw [← (ends hi hr).2]; cases r <;> first | rfl | cases hj

theorem wide_pos (G : P1921.St c P m x) (L : List ℕ) (k : RawChartKey c) (hk : k = keyOf c P m x ∨ ∀ j ∈ sweepSet c, 0 < durOf c k j) :
    ∀ j ∈ L, 0 < wide c k j := by
  intro j _
  by_cases h : j ∈ sweepSet c
  · rcases hk with rfl | hk
    · obtain ⟨r, h1, h2⟩ := P1752.mem_sweepSet.1 h
      have := sweep_piece G h1 h2; omega
    · unfold wide; rw [ite_eq_left h]; exact hk j h
  · unfold wide; rw [ite_eq_right h]; exact Nat.one_pos

/-- The places of two jumps of a caller are different. -/
theorem place_lt (G : P1921.St c P m x) {l l' : ℕ} (hl : AtJump c x P m a l) (h : l < l') : placeOf c P m x k' a l < placeOf c P m x k' a l' := by
  have h1 := place_jump G hl k'
  have h2 := T2093.place_mono (P := P) (m := m) (x := x) (k' := k') a (show l + 1 ≤ l' from h)
  omega

section
variable (S : Scene c P m x P' k' m' B W y) (E : Echo c P m x P' k' m' y)
include S E

theorem order (ha : a ∈ callers c) {t u : MosaicTime} (ht : IsCut c.key.requests a t) (hu : IsCut c.key.requests a u) :
    stp c P' m' y a t < stp c P' m' y a u ↔ stp c P m x a t < stp c P m x a u := by
  have G := st_x S
  obtain ⟨L, R⟩ := row_of S.chart S.code ha
  obtain ⟨q, h1, h2, h3⟩ := cut_row G R ht
  obtain ⟨q', h1', h2', h3'⟩ := cut_row G R hu
  rw [E.cut a ha t ht, E.cut a ha u hu, h3, h3', h2, h2', width_lt _ (wide_pos G L _ (.inr S.marked.dur)) h1', width_lt _ (wide_pos G L _ (.inl rfl)) h1']

theorem cut_len (ha : a ∈ callers c) {t : MosaicTime} (ht : IsCut c.key.requests a t) : stp c P' m' y a t ≤ (mosaicTrace y a).length := by
  have G := st_x S
  obtain ⟨L, R⟩ := row_of S.chart S.code ha
  obtain ⟨q, h1, -, h3⟩ := cut_row G R ht
  refine le_trans ?_ (T2093.steps S ha).1
  rw [S.drawn.length a ha, R.stop.2, E.cut a ha t ht, h3]
  conv_rhs => rw [← List.take_length (l := L)]
  exact width_le _ _ h1

theorem child (hb : b ∈ callers c) (h1 : b ≠ []) (h2 : b ≠ [0]) (i : ℕ) :
    childStep y b = designatedStep y P' (requests c) m' b.dropLast i ↔ childStep x b = designatedStep x P (requests c) m b.dropLast i := by
  have G := st_x S
  obtain ⟨l, h3, h4⟩ := S.drawn.born b hb h1 h2
  obtain ⟨_, -, h5, -⟩ := S.plays.2 b hb
  rw [h5 h1 h2, h4, h3]
  have ha := P1596.drop_mem hb h1 h2
  have hl : AtJump c x P m b.dropLast l := (G.entered_iff ha).1 (P1596.mem_entered.2 ⟨b, hb, ⟨h1, h2, rfl⟩, h3⟩)
  cases hx : designatedStep x P (requests c) m b.dropLast i with
  | some l' =>
    rw [E.jump _ _ _ hx, Option.some.injEq, Option.some.injEq]
    refine ⟨fun h => ?_, fun h => by rw [h]⟩
    have hl' := (jump_iff G).1 ⟨i, (by obtain ⟨r, _, _, g, -⟩ := P1921.desig_piece G hx; exact (List.getElem?_eq_some_iff.1 g).1), hx⟩
    rcases lt_trichotomy l l' with g | g | g
    · have := place_lt (k' := k') G hl g; omega
    · exact g
    · have := place_lt (k' := k') G hl' g; omega
  | none =>
    refine ⟨fun h => ?_, fun h => by cases h⟩
    exfalso
    have key : ∀ r, (requests c)[i]? = some r → r.isJump = true → r.address = b.dropLast → False := fun r g1 g2 g3 => by
      have g4 := P1921.piece_desig G g1 g2
      rw [g3] at g4
      cases hx.symm.trans g4
    unfold designatedStep at h
    cases hr : (requests c)[i]? with
    | none => rw [hr] at h; cases h
    | some r =>
      rw [hr] at h
      cases r with
      | bridge a ε | face a ε | chunk a ε t u =>
        dsimp only at h
        split_ifs at h with h6
        exact key _ hr rfl h6
      | _ => cases h

/-- The sides of the designated jumps. -/
theorem side : (H22.layout c P' m' y).map Prod.fst = (H22.layout c P m x).map Prod.fst := by
  have G := st_x S
  unfold H22.layout
  rw [List.map_map, List.map_map]
  refine List.ext_getElem? fun i => ?_
  rw [List.getElem?_map, List.getElem?_map]
  cases hi : (rq c)[i]? with
  | none =>
    have : ∀ (Q : ℝ) (n : MosaicMarks) (z : PalmSample), (P1751.piecesOf c Q n z)[i]? = none := fun Q n z => by
      unfold P1751.piecesOf; rw [P865.pieces_get, P865.pieceAt, hi]; rfl
    rw [this, this]; rfl
  | some r =>
    rw [show (P1751.piecesOf c P m x)[i]? = _ from P1598.pc_get hi, show (P1751.piecesOf c P' m' y)[i]? = _ from P1598.pc_get hi]
    simp only [Option.map_some, Option.some.injEq, Function.comp, P1598.pc_request]
    split_ifs with hj
    swap; · rfl
    obtain ⟨e, h1, h2, -⟩ := G.jump_data hi hj
    obtain ⟨l, e', f, g1, -, g3, -, g5, -⟩ := T2095.jump_y S E hi hj
    rw [h1, g5, List.map_singleton, List.map_singleton]
    have hl : (pc c x P m i r).first = l := Option.some.inj ((P1921.piece_desig G hi hj).symm.trans g1)
    rw [hl] at h2
    congr 1
    cases hR : P865.isRing r with
    | true =>
      obtain ⟨l', e₁, s, runs, runs', f', q1, q2, q3, q4, -⟩ := S.drawn.ring i r hi hR
      cases g1.symm.trans q1
      cases h2.symm.trans q2
      have q5 := congrArg Prod.fst (Option.some.inj (g3.symm.trans q4))
      dsimp only at q5
      rw [q3, q5]; rfl
    | false =>
      obtain ⟨a, ε, rfl⟩ : ∃ a ε, r = .bridge a ε := by
        cases r <;> simp [MosaicRequest.isJump, P865.isRing] at hj hR
        exact ⟨_, _, rfl⟩
      obtain ⟨l', e₁, s, n, n', f', q1, q2, q3, q4, -⟩ := S.drawn.bridge i a ε hi
      cases g1.symm.trans q1
      cases h2.symm.trans q2
      have q5 := congrArg Prod.fst (Option.some.inj (g3.symm.trans q4))
      dsimp only at q5
      rw [q3, q5]; rfl

/-! ## Rings -/

theorem ring_y {i : ℕ} {r : MosaicRequest} (hi : (requests c)[i]? = some r) (hc : isCut r = true) :
    hi_ c y P' m' i r ≤ len_ c y P' m' i r ∧ lo_ c y P' m' i r + outerOf c k' i = hi_ c y P' m' i r := by
  obtain ⟨-, h2, h3⟩ := T2095.cuts_y S E hi hc
  obtain ⟨_, _, -, -, -, h4, h5, -⟩ := T2095.slice_y S E hi (P1752.cut_chunk hc)
  refine ⟨?_, ?_⟩
  · rw [h2, h3]; exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  · change (pc c y P' m' i r).outerStart + _ = (pc c y P' m' i r).outerStop
    rw [h4, h5]

/-- A slice which lies before another one in x lies before it in y. -/
theorem slice_before {i j : ℕ} {r s : MosaicRequest} (hi : (requests c)[i]? = some r) (hj : (requests c)[j]? = some s) (hc : isCut r = true)
    (hc' : isCut s = true) (h : ringId c x P m i r = ringId c x P m j s) (hle : hi_ c x P m i r ≤ lo_ c x P m j s) :
    hi_ c y P' m' i r ≤ lo_ c y P' m' j s := by
  have G := st_x S
  have h1 := (T2095.cuts_y S E hi hc).2.1
  have h2 := (T2095.cuts_y S E hj hc').2.1
  have h3 := (ring_y S E hj hc').2
  have f := (slice_facts G.real hj hc').1
  have hsub : insert j (upTo c P m x i r) ⊆ upTo c P m x j s := by
    intro n hn
    rcases Finset.mem_insert.1 hn with rfl | hn
    · exact Finset.mem_filter.2 ⟨(mem_ringOf G.real G.link hj hc').2 ⟨s, hj, hc', rfl⟩, s, hj, le_rfl⟩
    · obtain ⟨g1, b, g2, g3⟩ := Finset.mem_filter.1 hn
      obtain ⟨b', g4, g5, g6⟩ := (mem_ringOf G.real G.link hi hc).1 g1
      exact Finset.mem_filter.2 ⟨(mem_ringOf G.real G.link hj hc').2 ⟨b', g4, g5, h.symm.trans g6⟩, b, g2, by omega⟩
  have hn : j ∉ upTo c P m x i r := fun hn => by
    obtain ⟨-, b, g2, g3⟩ := Finset.mem_filter.1 hn
    cases hj.symm.trans g2
    omega
  have h4 := Finset.sum_le_sum_of_subset (f := fun i => outerOf c k' i) hsub
  rw [Finset.sum_insert hn] at h4
  omega

theorem slices {i j : ℕ} {r s : MosaicRequest} (hi : (requests c)[i]? = some r) (hj : (requests c)[j]? = some s) (hc : isCut r = true)
    (hc' : isCut s = true) (h : ringId c x P m i r = ringId c x P m j s) :
    hi_ c y P' m' i r ≤ lo_ c y P' m' j s ↔ hi_ c x P m i r ≤ lo_ c x P m j s := by
  have G := st_x S
  refine ⟨fun h1 => ?_, slice_before S E hi hj hc hc' h⟩
  have f1 := (T2095.cuts_y S E hi hc).1
  have f2 := (T2095.cuts_y S E hj hc').1
  by_cases hij : i = j
  · subst hij
    cases hi.symm.trans hj
    omega
  · refine (ring_apart G.real hi hj hc h hij).resolve_right fun h2 => ?_
    have := slice_before S E hj hi hc' hc h.symm h2
    omega

/-! ## Balance -/

theorem level : P1300.SidesBalanced c P' y m' := by
  intro p hp e he s runs hs
  obtain ⟨i, r, hi, rfl, -⟩ := P1598.mem_pc hp
  have ha : r.address ∈ callers c := P1983.addr_mem hi
  suffices h : ∃ n f, (B.sheet r.address).steps[n]? = some (e.step, f) by
    obtain ⟨n, f, h⟩ := h
    exact S.drawn.even _ ha _ (List.mem_of_getElem? h) s runs hs
  by_cases hj : r.isJump = true
  · obtain ⟨l, e', f, -, -, g3, -, g5, -⟩ := T2095.jump_y S E hi hj
    rw [show (readMosaicPiece y P' _ m' i r).events = [e'] from g5, List.mem_singleton] at he
    exact ⟨_, f, he ▸ g3⟩
  · cases r with
    | sweep a t u =>
      have h1 : (pc c y P' m' i (.sweep a t u)).events = ((mosaicTrace y a).drop (pc c y P' m' i (.sweep a t u)).first).take
        ((pc c y P' m' i (.sweep a t u)).last - (pc c y P' m' i (.sweep a t u)).first) := rfl
      change e ∈ (pc c y P' m' i (.sweep a t u)).events at he
      rw [h1] at he
      obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 he
      rw [List.getElem?_take] at hn
      split_ifs at hn with h2
      rw [List.getElem?_drop] at hn
      have h3 := P1302.last_le_stop (P1598.pc_mem (x := y) (P := P') (m := m') hi)
      rw [P1598.pc_request] at h3
      have h4 := T2095.len_eq S E ha
      change (B.sheet a).steps.length = stopStep c y P' m' a at h4
      change (pc c y P' m' i (.sweep a t u)).last ≤ stopStep c y P' m' a at h3
      obtain ⟨e₁, q1, q2⟩ := T2095.step_y S ha (n := (pc c y P' m' i (.sweep a t u)).first + n) (by change _ < (B.sheet a).steps.length; omega)
      cases hn.symm.trans q1
      exact ⟨_, _, q2⟩
    | bridge | face | chunk => exact absurd rfl hj
    | _ => cases he

omit E in
theorem blue : palmBlue y = B.runs.length := by rw [← S.plays.1, P1598.central_length]

omit E in
theorem red : palmRed y = B.runs.sum := by
  have ha : [0] ∈ callers c := (S.chart.whole S.code).2.2.2.2
  obtain ⟨d, hd, -⟩ := S.plays.2 _ ha
  obtain ⟨p, hp, -, h1⟩ := P1984.root_callers hd
  have h2 := (size_y S ha h1).1
  rw [S.legal.roots.2.2.1] at h2
  rw [← (P874.central_split y hp).2.2.1]
  exact h2.trans (by simp [rimView])

theorem parallel : Parallel c P m x P' m' y where
  kind := {
    rank := S.marked.rank
    side := side S E
    birth := fun a ha => by
      obtain ⟨_, -, -, h, -⟩ := S.plays.2 a ha
      exact h.trans (S.birth a ha)
    order := fun a ha t u ht hu => order S E ha ht hu
    child := fun b hb h1 h2 i _ => child S E hb h1 h2 i }
  shape := S.marked.shape
  window := S.marked.window
  caller := fun a ha => by
    obtain ⟨d, hd, -⟩ := S.plays.2 a ha
    have h := (S.legal.own a ha).1
    rw [← (size_y S ha hd).1] at h
    unfold P965.rimLen
    rw [hd, Option.map_some, Option.getD_some, P656.boundary_length]
    exact_mod_cast h
  index := fun a hr => index S hr
  cut := fun a ha t ht => cut_len S E ha ht
  desig := fun i r hi hj => by rw [E.jump _ _ _ (P1921.piece_desig (st_x S) hi hj)]; rfl
  ring := fun i r hi hc => ⟨(T2095.cuts_y S E hi hc).1, (ring_y S E hi hc).1⟩
  slices := fun i j r s hi hj hc hc' h => slices S E hi hj hc hc' h
  unit := S.marked.unit

end

/-- **Gap 7 of the plan P1987.** -/
theorem Gap7_of : ReadParallel := fun _ _ _ _ _ _ _ _ _ _ _ S E =>
  ⟨parallel S E, level S E, by rw [blue S]; exact S.legal.ring, by rw [blue S, red S]; exact S.window⟩

end CriticalFK.P2016.T2094
#print axioms CriticalFK.P2016.T2094.Gap7_of
