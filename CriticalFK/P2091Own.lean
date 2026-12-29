import CriticalFK.P2091Show
import CriticalFK.P1960Read
import CriticalFK.P1984Swap

/-! P2091: a chart x shows the pieces of a caller with the data of its own key (`own_show`), a blueprint drawn with the key k' shows them with the data
of k' (`drawn_show`); so a jump of x has the same rank in the blueprint (`rank_move`). -/
noncomputable section
open Set
open scoped Classical BigOperators
namespace CriticalFK.P2091
open I01 P1402 P1893 P1987 P1923
open P1302 (callers stopStep)
open P1751 (requests)
open P1752 (durOf sweepSet outerOf pieceOf)
open P1984 (Counts jumps)

variable {c : FiniteChartCode} {P P' : ℝ} {m : MosaicMarks} {x : PalmSample} {a : S12.Address} {L : List ℕ} {k' : RawChartKey c} {B : Blueprint}

/-- The slices of the ring at which the request j of the caller a lies. -/
def slices (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) (a : S12.Address) (j : ℕ) : Finset ℕ :=
  P1987.ringAt c P m x a ((designatedStep x P (requests c) m a j).getD 0)

theorem ring_jump {r : MosaicRequest} (h : P865.isRing r = true) : r.isJump = true ∧ r.isChunk = true ∧ isUp r = true := by
  cases r <;> simp_all [P865.isRing, MosaicRequest.isJump, MosaicRequest.isChunk, isUp]

theorem slices_eq (G : P1921.St c P m x) {j : ℕ} {r} (hj : (requests c)[j]? = some r) (hr : r.isJump = true) :
    slices c P m x r.address j = P1987.ringAt c P m x r.address (pieceOf c x P m j r).first := by
  have h : designatedStep x P (requests c) m r.address j = some (pieceOf c x P m j r).first := P1921.piece_desig G hj hr
  rw [slices, h, Option.getD_some]

theorem fair (G : P1921.St c P m x) {n : ℕ} (R : Row c P m x a n L) : Fair c L (slices c P m x a) where
  kind j hj := by obtain ⟨r, h1, -, h2, -⟩ := R.kind j hj; exact ⟨r, h1, h2⟩
  ring j hj r hr h := by
    obtain ⟨r', h1, h2, -⟩ := R.kind j hj
    rw [hr, Option.some.injEq] at h1
    subst h1 h2
    refine ⟨⟨j, ?_⟩, fun i hi => ?_⟩
    · rw [slices_eq G hr (ring_jump h).1]
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (List.getElem?_eq_some_iff.1 hr).1, r, hr, h, rfl, P1921.piece_desig G hr (ring_jump h).1⟩
    · obtain ⟨-, s, g1, g2, -⟩ := Finset.mem_filter.1 hi
      exact ⟨s, g1, g2⟩

/-! ## The chart x -/

theorem outer_own {i : ℕ} {r} (hi : (requests c)[i]? = some r) (hr : r.isChunk = true) :
    P865.outerAt x P m (requests c) i = (outerOf c (keyOf c P m x) i : ℤ) := by
  have hlt : chunkRank (requests c) i < c.key.schema.chunks := (List.getElem?_eq_some_iff.mp (P865.filter_get MosaicRequest.isChunk _ hi hr)).1
  have h : outerOf c (keyOf c P m x) i = (pieceOf c x P m i r).outerStop - (pieceOf c x P m i r).outerStart :=
    P1302.keyOuter_eq (c := c) ⟨_, hlt⟩ (P865.outer_value hi hr)
  rw [h]
  simp only [P865.outerAt, P865.pieceAt, hi, Option.map_some, Option.getD_some]
  rfl

theorem bridge_own {j a ε} (hj : (requests c)[j]? = some (.bridge a ε)) {e} (he : (pieceOf c x P m j (.bridge a ε)).events = [e]) {s n}
    (hs : e.step = .bridge s n) : (n : ℤ) = val c (keyOf c P m x) (.bridge j) := by
  obtain ⟨i, hi, he'⟩ := List.getElem_of_mem (P1960.bridge_mem hj)
  have h : ∃ i : Fin c.firsts, c.key.schema.first[i] = S12.CoordinateKey.bridge j := ⟨⟨i, hi⟩, he'⟩
  unfold val firstValue
  rw [dite_eq_left h]
  have h2 : (rawChartKey c x P m).2.2.1 h.choose = mosaicFirstValue x P c.key.requests m (.bridge j) := by
    simp only [rawChartKey, chartCoordinates]
    rw [h.choose_spec]
  rw [h2]
  have hp : (finiteMosaicPieces x P c.key.requests m)[j]? = some (pieceOf c x P m j (.bridge a ε)) := P1302.piece_at hj
  simp [mosaicFirstValue, hp, he, hs]

/-- The ring at a designated jump has the length which the own key gives. -/
theorem ring_own (G : P1921.St c P m x) {j : ℕ} {r} (hj : (requests c)[j]? = some r) (hr : P865.isRing r = true) {e s runs}
    (he : (mosaicTrace x r.address)[(pieceOf c x P m j r).first]? = some e) (hs : e.step = .face s runs) :
    runs.length = ∑ i ∈ slices c P m x r.address j, outerOf c (keyOf c P m x) i := by
  have h0 : j ∈ P865.rings (requests c) r.address := P865.mem_rings.2 ⟨r, hj, hr, rfl⟩
  have h1 : P865.firstAt x P m (requests c) j = (pieceOf c x P m j r).first := P865.firstAt_eq hj
  have h2 := (P865.ring_lengths G.adm h0 (h1 ▸ he) hs).1
  have h3 : (P865.rings (requests c) r.address).filter (fun i => P865.firstAt x P m (requests c) i = P865.firstAt x P m (requests c) j) =
      slices c P m x r.address j := by
    rw [slices_eq G hj (ring_jump hr).1]
    ext i
    rw [Finset.mem_filter, P865.mem_rings, h1]
    unfold P1987.ringAt
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨⟨r', g1, g2, g3⟩, g4⟩
      refine ⟨Finset.mem_range.2 (List.getElem?_eq_some_iff.1 g1).1, r', g1, g2, g3, ?_⟩
      rw [P865.firstAt_eq g1] at g4
      rw [← g3, ← g4, g3]
      exact g3 ▸ P1921.piece_desig G g1 (ring_jump g2).1
    · rintro ⟨-, r', g1, g2, g3, g4⟩
      refine ⟨⟨r', g1, g2, g3⟩, ?_⟩
      have g5 := P1921.piece_desig G g1 (ring_jump g2).1
      rw [g3] at g5
      rw [P865.firstAt_eq g1]
      exact Option.some.inj (g5.symm.trans g4)
  have h4 : (∑ i ∈ slices c P m x r.address j, (outerOf c (keyOf c P m x) i : ℤ)) = runs.length := by
    rw [← h3, ← h2]
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨r', g1, g2, -⟩ := P865.mem_rings.1 (Finset.mem_filter.1 hi).1
    exact (outer_own g1 (ring_jump g2).2.1).symm
  exact_mod_cast h4.symm

/-- Every ring step before the stop is balanced. -/
theorem even_own (W : H22.Whole c P m x) (ha : a ∈ callers c) {t : ℕ} (ht : t < stopStep c x P m a) {e} (he : (mosaicTrace x a)[t]? = some e)
    {s runs} (hs : e.step = .face s runs) : |(runs.sum : ℝ) - runs.length| ≤ P ^ (3/4 : ℝ) := by
  have G := P1921.st_of W
  rcases G.covered ha ht with ⟨i, hi⟩ | hi
  · exact W.2.1.1 _ (P1598.sw_mem i) e (P1984.event_mem G hi he) s runs hs
  · obtain ⟨j, r, h1, h2, rfl, h4⟩ := (G.entered_iff ha).1 hi
    obtain ⟨e', g1, g2, -⟩ := G.jump_data h1 h2
    rw [h4, he, Option.some.injEq] at g2
    subst g2
    exact W.2.1.1 _ (P1598.pc_mem h1) e (by rw [g1]; simp) s runs hs

theorem own_show (hP : 0 < P) (W : H22.Whole c P m x) (ha : a ∈ callers c) (R : Row c P m x a (stopStep c x P m a) L) :
    Show c (keyOf c P m x) P L (slices c P m x a) ((mosaicTrace x a).map (·.step)) where
  pos := hP
  sweep q j r hq hj hr := by
    obtain ⟨r', h1, h2, -⟩ := R.kind j (List.mem_of_getElem? hq)
    rw [hj, Option.some.injEq] at h1
    subst h1
    rw [← (R.first q j r hq hj).1, show durOf c (keyOf c P m x) j = _ from (P1752.durOf_eq W.1 hj hr).2]
    cases r with
    | sweep b t u =>
      have h2 : b = a := h2
      subst h2
      rw [show keyWord c (keyOf c P m x) (sweepRank (requests c) j) = _ from P1960.word_eq hj, ← List.map_drop, ← List.map_take, List.map_map]
      rfl
    | _ => cases hr
  bridge q j b ε hq hj := by
    obtain ⟨r', h1, h2, -⟩ := R.kind j (List.mem_of_getElem? hq)
    rw [hj, Option.some.injEq] at h1
    subst h1
    obtain ⟨e, g1, -, g3, g4⟩ := P1960.jump_get W.1 hj rfl
    obtain ⟨s, n, g5⟩ : ∃ s k, e.step = .bridge s k := by simpa [isUp] using g4
    rw [h2] at g3
    refine ⟨s, n, ?_, bridge_own hj g1 g5⟩
    rw [← (R.first q j _ hq hj).1, List.getElem?_map]
    exact (congrArg (Option.map _) g3).trans (by rw [Option.map_some, g5])
  ring q j r hq hj hr := by
    obtain ⟨r', h1, h2, -⟩ := R.kind j (List.mem_of_getElem? hq)
    rw [hj, Option.some.injEq] at h1
    subst h1 h2
    obtain ⟨e, g1, -, g3, g4⟩ := P1960.jump_get W.1 hj (ring_jump hr).1
    obtain ⟨s, runs, g5⟩ : ∃ s runs, e.step = .face s runs := by simpa [(ring_jump hr).2.2] using g4
    refine ⟨s, runs, ?_, ring_own (P1921.st_of W) hj hr g3 g5⟩
    rw [← (R.first q j _ hq hj).1, List.getElem?_map]
    exact (congrArg (Option.map _) g3).trans (by rw [Option.map_some, g5])
  even t ht s runs h := by
    rw [← R.stop.1] at ht
    rw [List.getElem?_map] at h
    obtain ⟨e, h1, h2⟩ := Option.map_eq_some_iff.1 h
    exact even_own W ha ht h1 h2

/-! ## The blueprint -/

theorem drawn_show (hP : 0 < P') (G : P1921.St c P m x) (ha : a ∈ callers c) (R : Row c P m x a (stopStep c x P m a) L) (D : Drawn c P m x P' k' B) :
    Show c k' P' L (slices c P m x a) ((B.sheet a).steps.map Prod.fst) where
  pos := hP
  sweep q j r hq hj hr := by
    obtain ⟨r', h1, h2, -⟩ := R.kind j (List.mem_of_getElem? hq)
    rw [hj, Option.some.injEq] at h1
    subst h1
    rw [← (R.first q j r hq hj).2 k']
    cases r with
    | sweep b t u =>
      have h2 : b = a := h2
      subst h2
      rw [← D.word j b t u hj, ← List.map_drop, ← List.map_take, List.map_map]
      rfl
    | _ => cases hr
  bridge q j b ε hq hj := by
    obtain ⟨r', h1, h2, -⟩ := R.kind j (List.mem_of_getElem? hq)
    rw [hj, Option.some.injEq] at h1
    subst h1
    have h2 : b = a := h2
    subst h2
    obtain ⟨l, e, s, n, n', f, g1, -, -, g4, g5⟩ := D.bridge j b ε hj
    have g6 : designatedStep x P (requests c) m b j = some (pieceOf c x P m j (.bridge b ε)).first := P1921.piece_desig G hj rfl
    obtain rfl := Option.some.inj (g6.symm.trans g1)
    refine ⟨s, n', ?_, g5⟩
    rw [← (R.first q j _ hq hj).2 k', List.getElem?_map, g4]; rfl
  ring q j r hq hj hr := by
    obtain ⟨r', h1, h2, -⟩ := R.kind j (List.mem_of_getElem? hq)
    rw [hj, Option.some.injEq] at h1
    subst h1 h2
    obtain ⟨l, e, s, runs, runs', f, g1, -, -, g4, g5⟩ := D.ring j r hj hr
    have g6 : designatedStep x P (requests c) m r.address j = some (pieceOf c x P m j r).first := P1921.piece_desig G hj (ring_jump hr).1
    obtain rfl := Option.some.inj (g6.symm.trans g1)
    refine ⟨s, runs', ?_, ?_⟩
    · rw [← (R.first q j _ hq hj).2 k', List.getElem?_map, g4]; rfl
    · rw [slices_eq G hj (ring_jump hr).1]; exact g5.length
  even t _ s runs h := by
    rw [List.getElem?_map] at h
    obtain ⟨e, h1, h2⟩ := Option.map_eq_some_iff.1 h
    exact D.even a ha e (List.mem_of_getElem? h1) s runs h2

/-- **A designated jump of x has the same rank in the blueprint.** -/
theorem rank_move {θ θ' : ℝ} {N : ℕ → Bool → ℕ} {Br : ℕ → Prop} {Ri : Finset ℕ → Prop} (hP : 0 < P) (hP' : 0 < P') (hd : Draft c P m x)
    (hc : codeAt c P m x = c) (D : Drawn c P m x P' k' B) (K : Near c (keyOf c P m x) P θ N Br Ri) (K' : Near c k' P' θ' N Br Ri)
    {f : Bool} {rank l : ℕ} (hl : P1598.AtJump c x P m a l) (h : (jumps ((mosaicTrace x a).map (·.step)) f θ)[rank]? = some l) :
    (bigSteps (B.sheet a).steps f θ')[rank]? = some (placeOf c P m x k' a l) := by
  have W := hd.whole hc
  have G := P1921.st_of W
  obtain ⟨i, r, h1, h2, rfl, rfl⟩ := hl
  obtain ⟨e, -, -, h3, h4, ha⟩ := G.jump_data h1 h2
  obtain ⟨L, R⟩ := row_of hd hc ha
  obtain ⟨j, hj, s, g1, g2, g3⟩ := R.jump i _ (P1921.piece_desig G h1 h2) (by omega)
  obtain ⟨q, hq⟩ := List.mem_iff_getElem?.1 hj
  obtain ⟨s', g4, g5, -⟩ := R.kind j hj
  rw [g1, Option.some.injEq] at g4
  subst g4
  have g6 := P1921.piece_desig G g1 g2
  rw [g5] at g6
  have g7 := Option.some.inj (g6.symm.trans g3)
  have g8 := R.first q j s hq g1
  rw [show (pieceOf c x P m j s).first = _ from g7] at g8
  rw [P1984.big_jumps, g8.2 k']
  exact rank_same (own_show hP W ha R) K (drawn_show hP' G ha R D) K' (fair G R) hq g1 g2 (by rw [← g8.1]; exact h)

end CriticalFK.P2091
