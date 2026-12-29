import CriticalFK.P1336Stage

/-! P1336: the operation of one piece changes the lengths as `Op.step` says; the pieces of a caller in their order. -/
noncomputable section
open Set
open scoped Classical BigOperators
namespace CriticalFK.P1336
open S08 I01 S03 P872 P873 P865 P1514 P1683

variable {x : PalmSample} {P : ℝ} {m : MosaicMarks} {c : FiniteChartCode}

/-- The operation of the request number `i`; `sd` is the side of its step. -/
def mk (c : FiniteChartCode) (sd : ℕ → F14.Side) (i : ℕ) : P881.Op :=
  match (P1683.reqs c)[i]? with
  | some (.sweep _ _ _) => .sweep i
  | some (.bridge _ _) => .bridge i (sd i)
  | _ => .ring i (sd i)

theorem coord {i : ℕ} {r : MosaicRequest} (h : (P1683.reqs c)[i]? = some r) {k : S12.CoordinateKey}
    (hk : k ∈ requestCoordinates (P1683.reqs c) i r) (hn : ∀ b n, k ≠ .freshMark b n) :
    P881.val c (chartCoordinates c.key x P m).Y k = mosaicFirstValue x P c.key.requests m k := by
  have hm := P881.key_mem h hk hn
  have hi := List.idxOf_lt_length_iff.mpr hm
  have he : c.key.schema.first[(⟨_, hi⟩ : Fin c.key.schema.first.length)] = k := List.getElem_idxOf hi
  unfold P881.val
  rw [dite_eq_left hm]
  simp only [chartCoordinates]
  rw [he]
  cases k <;> first | rfl | exact absurd rfl (hn _ _)

/-- The slices of one ring at this stage. -/
def ringAt (x : PalmSample) (P : ℝ) (m : MosaicMarks) (c : FiniteChartCode) (n : S12.Address) (i : ℕ) : Finset ℕ :=
  (rings (P1683.reqs c) n).filter fun j => firstAt x P m (P1683.reqs c) j = firstAt x P m (P1683.reqs c) i

theorem step_eq (A : Adm x P (P1683.reqs c) m) {R : ℕ → Finset ℕ} {sd : ℕ → F14.Side} {n i r} (h : Moves (P1683.reqs c) n i r)
    (hR : isRing r = true → R i = ringAt x P m c n i)
    (hs : r.isJump = true → ∀ e : PeelEvent (ST1.representative x.2.1.1.1),
      (mosaicTrace x n)[firstAt x P m (P1683.reqs c) i]? = some e → sideOf e.step = sd i) :
    (mk c sd i).step c R (chartCoordinates c.key x P m).Y (ln x n (firstAt x P m (P1683.reqs c) i)) =
      ln x n (lastAt x P m (P1683.reqs c) i) := by
  obtain ⟨hi, ha, hk⟩ := id h
  rcases hk with hk | hk
  · obtain ⟨t, u, rfl⟩ : ∃ t u, r = .sweep n t u := by
      cases r <;> simp [MosaicRequest.isSweep] at hk
      subst ha; exact ⟨_, _, rfl⟩
    have hv := A.valid i _ hi
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hv.2.1
    obtain ⟨z', hz'⟩ := Option.isSome_iff_exists.mp hv.2.2.1
    have s1 : mosaicState x n (firstAt x P m (P1683.reqs c) i) = some z := by rw [firstAt_eq hi]; exact hz
    have s2 : mosaicState x n (lastAt x P m (P1683.reqs c) i) = some z' := by rw [lastAt_eq hi]; exact hz'
    have e1 := coord (x := x) (P := P) (m := m) hi (k := .sweepLeft (sweepRank (P1683.reqs c) i)) (by simp [requestCoordinates]) (by simp)
    have e2 := coord (x := x) (P := P) (m := m) hi (k := .sweepRight (sweepRank (P1683.reqs c) i)) (by simp [requestCoordinates]) (by simp)
    simp only [mosaicFirstValue, sweep_value hi rfl, Option.map_some, Option.getD_some, MosaicPiece.sideChange, hz, hz'] at e1 e2
    have hm : mk c sd i = .sweep i := by unfold mk; rw [hi]
    rw [hm, ln_eq s1, ln_eq s2]
    simp only [P881.Op.step]
    change (_ + P881.val c _ (.sweepLeft (sweepRank (P1683.reqs c) i)), _ + P881.val c _ (.sweepRight (sweepRank (P1683.reqs c) i))) = _
    rw [e1, e2]
    ext <;> dsimp only <;> ring
  · obtain ⟨d, z, e, hd, hz, he, hb, hev, hl⟩ := jump_data A hi ha hk
    obtain ⟨z', hz', hpe, -, -, h1⟩ := step_data hd he
    obtain rfl := Option.some.inj (hz.symm.trans hz')
    have side := hs hk e he
    have len := hpe.2.2.2.1
    rw [hl, ln_eq hz, ln_eq h1]
    rcases jump_kind A hi hk ha he with ⟨⟨s, j, hst⟩, hb', -⟩ | ⟨⟨s, runs, hst⟩, hb', hr⟩
    · obtain ⟨a, ε, rfl⟩ : ∃ a ε, r = .bridge a ε := by cases r <;> simp_all [isBridge]
      have hm : mk c sd i = .bridge i s := by
        unfold mk; rw [hi, ← side, hst]; rfl
      have e1 := coord (x := x) (P := P) (m := m) hi (k := .bridge i) (by simp [requestCoordinates]) (by simp)
      simp only [mosaicFirstValue, piece_get hi, Option.bind_some, hev, List.head?_cons, Option.map_some, hst] at e1
      rw [hst] at len
      rw [hm]
      simp only [P881.Op.step, e1]
      cases s <;> simp only [lengthStep, SideLengths.get, SideLengths.set] at len <;>
        obtain ⟨hh, len⟩ := Option.ite_none_right_eq_some.mp len <;>
        rw [← Option.some.inj len] <;> simp only [P881.shift] <;> ext <;> dsimp only <;> omega
    · have h0 : i ∈ rings (P1683.reqs c) n := mem_rings.2 ⟨r, hi, hr, ha⟩
      obtain ⟨L, -⟩ := ring_lengths A h0 he hst
      have hm : mk c sd i = .ring i s := by
        unfold mk; rw [hi, ← side, hst]
        cases r <;> simp_all [isRing, sideOf]
      have e1 : P881.outerTotal c R (chartCoordinates c.key x P m).Y i = runs.length := by
        rw [← L]
        unfold P881.outerTotal
        rw [hR hr]
        refine Finset.sum_congr rfl fun k hk => ?_
        obtain ⟨r', hr', hc'⟩ := slice_chunk (Finset.mem_filter.1 hk).1
        refine (coord (x := x) (P := P) (m := m) hr' (k := .outer (chunkRank (P1683.reqs c) k))
          (by cases r' <;> simp_all [MosaicRequest.isChunk, requestCoordinates]) (by simp)).trans ?_
        simp [mosaicFirstValue, outer_value hr' hc', outerAt, pieceAt, hr']
      rw [hst] at len
      rw [hm]
      simp only [P881.Op.step, e1]
      cases s <;> simp only [lengthStep, SideLengths.get, SideLengths.set] at len <;>
        obtain ⟨hh, len⟩ := Option.ite_none_right_eq_some.mp len <;>
        rw [← Option.some.inj len] <;> simp only [P881.shift] <;> ext <;> dsimp only <;> omega

/-- `I` lists one piece of the caller `n` for each step at which a piece begins, in the order of these steps. -/
structure Order (x : PalmSample) (P : ℝ) (m : MosaicMarks) (c : FiniteChartCode) (n : S12.Address) (N : ℕ) (I : Fin N → ℕ) : Prop where
  mem : ∀ k, ∃ r, Moves (P1683.reqs c) n (I k) r
  mono : StrictMono fun k => firstAt x P m (P1683.reqs c) (I k)
  all : ∀ i r, Moves (P1683.reqs c) n i r → ∃ k, firstAt x P m (P1683.reqs c) i = firstAt x P m (P1683.reqs c) (I k)

theorem order_exists (x : PalmSample) (P : ℝ) (m : MosaicMarks) (c : FiniteChartCode) (n : S12.Address) :
    ∃ N I, Order x P m c n N I := by
  let F : Finset ℕ := ((Finset.range (P1683.reqs c).length).filter fun i => ∃ r, Moves (P1683.reqs c) n i r).image
    (firstAt x P m (P1683.reqs c))
  let e := F.orderEmbOfFin rfl
  have hF : ∀ k, ∃ i, (∃ r, Moves (P1683.reqs c) n i r) ∧ firstAt x P m (P1683.reqs c) i = e k := fun k => by
    obtain ⟨i, hi, h⟩ := Finset.mem_image.1 (F.orderEmbOfFin_mem rfl k)
    exact ⟨i, (Finset.mem_filter.1 hi).2, h⟩
  choose I h1 h2 using hF
  refine ⟨F.card, I, h1, fun k k' h => ?_, fun i r h => ?_⟩
  · dsimp only; rw [h2, h2]; exact e.strictMono h
  · have : firstAt x P m (P1683.reqs c) i ∈ (F : Set ℕ) := Finset.mem_coe.2 (Finset.mem_image_of_mem _
      (Finset.mem_filter.2 ⟨Finset.mem_range.2 (List.getElem?_eq_some_iff.mp h.1).1, r, h⟩))
    rw [← Finset.range_orderEmbOfFin F rfl] at this
    obtain ⟨k, hk⟩ := this
    exact ⟨k, by rw [h2]; exact hk.symm⟩

theorem moves_works {n i r} (h : Moves (P1683.reqs c) n i r) : Works (P1683.reqs c) n i r :=
  ⟨h.1, h.2.1, h.2.2.elim .inl fun h => .inr (.inl h)⟩

theorem Order.same {y : PalmSample} {P' : ℝ} {n N I} (O : Order x P m c n N I) (E : Same x P y P' (P1683.reqs c) m) :
    Order y P' m c n N I := by
  refine ⟨O.mem, fun k k' h => ?_, fun i r h => ?_⟩
  · obtain ⟨r, hr⟩ := O.mem k
    obtain ⟨r', hr'⟩ := O.mem k'
    exact (E.lt (works_named (moves_works hr)) (u := .first (I k)) (w := .first (I k')) ⟨r, moves_works hr⟩ ⟨r', moves_works hr'⟩).1 (O.mono h)
  · obtain ⟨k, hk⟩ := O.all i r h
    obtain ⟨r', hr'⟩ := O.mem k
    exact ⟨k, (E.eq (works_named (moves_works h)) (u := .first i) (w := .first (I k)) ⟨r, moves_works h⟩ ⟨r', moves_works hr'⟩).1 hk⟩

/-- **No gap**: the piece before a step `T` at which a piece or the terminal begins ends at `T`. -/
theorem Order.seam {n N I} (O : Order x P m c n N I) (A : Adm x P (P1683.reqs c) m) (S : Sit x P (P1683.reqs c) m) {T k : ℕ}
    (hT : ∃ i r, Moves (P1683.reqs c) n i r ∧ lastAt x P m (P1683.reqs c) i = T)
    (hk : ∀ l : Fin N, firstAt x P m (P1683.reqs c) (I l) < T ↔ (l : ℕ) < k) (hN : k ≤ N) :
    ∃ l : Fin N, k = l + 1 ∧ lastAt x P m (P1683.reqs c) (I l) = T := by
  obtain ⟨i, r, h, rfl⟩ := hT
  obtain ⟨l, hl⟩ := O.all i r h
  obtain ⟨r', hr'⟩ := O.mem l
  have hlt := moves_lt A h
  have h1 := (hk l).1 (hl ▸ hlt)
  refine ⟨l, ?_, (last_same A S h hr' hl).symm⟩
  by_contra hne
  have h2 : (l : ℕ) + 1 < N := by omega
  have h3 := (hk ⟨l + 1, h2⟩).2 (by dsimp only; omega)
  have h4 : firstAt x P m (P1683.reqs c) (I l) < firstAt x P m (P1683.reqs c) (I ⟨l + 1, h2⟩) :=
    O.mono (Fin.lt_def.2 (Nat.lt_succ_self _))
  obtain ⟨s, hs⟩ := O.mem ⟨l + 1, h2⟩
  have h5 := moves_lt A hs
  have hd : i ≠ I ⟨l + 1, h2⟩ := by rintro rfl; omega
  rcases moves_apart A h hs hd with h6 | h6 | h6 <;> omega

end CriticalFK.P1336
