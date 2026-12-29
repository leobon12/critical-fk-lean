import CriticalFK.P2112Ord

/-! P2112, part 3: the rings. In x every slice begins at 0 or where a slice of the same ring ends, and one ends at the end of the ring; `SameClock.slices` and `ends` carry this to y, so the rings of y are full. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal NNReal BigOperators
namespace CriticalFK.P2112
open I01 S03 P873 P865 P1995
open P1302 (callers childStep)
open P1598 (rq pc pc_request pc_get pc_mem mem_pc)
open P2069 (Stage SameClock)

variable {c c' : FiniteChartCode} {P P' : ℝ} {m m' : MosaicMarks} {x y : PalmSample}

/-- Two slices of one ring. -/
structure Mates (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) (i j : ℕ) (r s : MosaicRequest) : Prop where
  chunk : r.isChunk = true
  chunk' : s.isChunk = true
  moves : P866.moves r = P866.moves s
  address : r.address = s.address
  first : (pc c x P m i r).first = (pc c x P m j s).first

theorem central_first (i : ℕ) (t u : MosaicTime) : (pc c x P m i (.central t u)).first = 0 := rfl

theorem ring_central (i : ℕ) (t u : MosaicTime) : ringOf (pc c x P m i (.central t u)) = palmBlue x := by
  unfold ringOf P1302.place; rw [pc_request]

theorem chunk_cases {r : MosaicRequest} (h : r.isChunk = true) : isRing r = true ∨ ∃ t u, r = .central t u := by
  cases r <;> first | exact .inl rfl | exact .inr ⟨_, _, rfl⟩ | cases h

theorem ring_moves {r : MosaicRequest} (h : isRing r = true) : P866.moves r = true ∧ r.isChunk = true := by
  cases r <;> first | exact ⟨rfl, rfl⟩ | cases h

/-- The number of outer bases of the ring of a designated jump. -/
theorem ring_face {i : ℕ} {r : MosaicRequest} (hi : (rq c)[i]? = some r) (hR : isRing r = true) {l : ℕ} (hd : designatedStep x P (rq c) m r.address i = some l) :
    ∃ e s runs, (mosaicTrace x r.address)[(pc c x P m i r).first]? = some e ∧ (pc c x P m i r).events = [e] ∧ e.step = .face s runs ∧ ringOf (pc c x P m i r) = runs.length := by
  obtain ⟨e, h1, h2, -, h3, -, -, h4⟩ := P1983.jump_of hi (ring_jump hR).1 hd
  rcases h4 with ⟨-, h⟩ | ⟨s, runs, hs, -, h5, h6⟩
  · rw [hR] at h; cases h
  refine ⟨e, s, runs, h2.symm ▸ h1, h3, hs, ?_⟩
  unfold ringOf
  rw [pc_request]
  cases r with
  | face a ε => exact (h5 a ε rfl).2
  | chunk a ε t u => exact (h6 a ε t u rfl).2.2
  | _ => cases hR

namespace Pair
variable (Q : Pair c P m x c' P' m' y)
include Q

theorem step_y {i : ℕ} {r r' : MosaicRequest} (hi : (rq c)[i]? = some r) (hi' : (rq c')[i]? = some r') (hR : isRing r = true) : isRing r' = true := by
  have h := (Q.form.form i r r' hi hi').1
  cases r <;> cases r' <;> first | rfl | exact h.elim | cases hR

/-- Slices of one ring have the same ring. -/
theorem ring_same {i j : ℕ} {r s : MosaicRequest} (hi : (rq c)[i]? = some r) (hj : (rq c)[j]? = some s) (M : Mates c P m x i j r s) : ringOf (pc c x P m i r) = ringOf (pc c x P m j s) := by
  rcases chunk_cases M.chunk with h | ⟨t, u, rfl⟩ <;> rcases chunk_cases M.chunk' with h' | ⟨t', u', rfl⟩
  · obtain ⟨e, a, runs, h1, -, h2, h3⟩ := ring_face hi h (Q.jump_x hi (ring_jump h).1)
    obtain ⟨e', a', runs', h1', -, h2', h3'⟩ := ring_face hj h' (Q.jump_x hj (ring_jump h').1)
    rw [← M.address, ← M.first] at h1'
    cases h1.symm.trans h1'
    cases h2.symm.trans h2'
    rw [h3, h3']
  · exact absurd (M.moves.symm.trans (ring_moves h).1) Bool.false_ne_true
  · exact absurd (M.moves.trans (ring_moves h').1) Bool.false_ne_true
  · rw [ring_central, ring_central]

theorem ring_same_y {i j : ℕ} {r s r' s' : MosaicRequest} (hi : (rq c)[i]? = some r) (hj : (rq c)[j]? = some s) (hi' : (rq c')[i]? = some r') (hj' : (rq c')[j]? = some s')
    (M : Mates c' P' m' y i j r' s') : ringOf (pc c' y P' m' i r') = ringOf (pc c' y P' m' j s') := by
  have hr := (Q.form.form i r r' hi hi').1
  have hs := (Q.form.form j s s' hj hj').1
  rcases chunk_cases M.chunk with h | ⟨t, u, rfl⟩ <;> rcases chunk_cases M.chunk' with h' | ⟨t', u', rfl⟩
  · obtain ⟨e, a, runs, h1, -, h2, h3⟩ := ring_face hi' h (Q.jump_y hi hi' (by rw [← P2070.SR.jump hr]; exact (ring_jump h).1))
    obtain ⟨e', a', runs', h1', -, h2', h3'⟩ := ring_face hj' h' (Q.jump_y hj hj' (by rw [← P2070.SR.jump hs]; exact (ring_jump h').1))
    rw [← M.address, ← M.first] at h1'
    cases h1.symm.trans h1'
    cases h2.symm.trans h2'
    rw [h3, h3']
  · exact absurd (M.moves.symm.trans (ring_moves h).1) Bool.false_ne_true
  · exact absurd (M.moves.trans (ring_moves h').1) Bool.false_ne_true
  · rw [ring_central, ring_central]

/-- Mates in x are mates in y and conversely. -/
theorem mates {i j : ℕ} {r r' s s' : MosaicRequest} (hi : (rq c)[i]? = some r) (hi' : (rq c')[i]? = some r') (hj : (rq c)[j]? = some s) (hj' : (rq c')[j]? = some s') :
    Mates c P m x i j r s ↔ Mates c' P' m' y i j r' s' := by
  have hr := (Q.form.form i r r' hi hi').1
  have hs := (Q.form.form j s s' hj hj').1
  have key : ∀ (h1 : r.isChunk = true) (h2 : s.isChunk = true) (h3 : P866.moves r = P866.moves s) (h4 : r.address = s.address),
      ((pc c x P m i r).first = (pc c x P m j s).first ↔ (pc c' y P' m' i r').first = (pc c' y P' m' j s').first) := by
    intro h1 h2 h3 h4
    rcases chunk_cases h1 with h | ⟨t, u, rfl⟩
    · exact Q.first_eq hi hi' hj hj' (ring_moves h).1 (h3 ▸ (ring_moves h).1) h4
    · rcases chunk_cases h2 with h' | ⟨t', u', rfl⟩
      · exact absurd (h3.trans (ring_moves h').1) Bool.false_ne_true
      · cases r' <;> first | exact hr.elim | skip
        cases s' <;> first | exact hs.elim | skip
        exact iff_of_true rfl rfl
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨(P2070.SR.chunk hr).trans h1, (P2070.SR.chunk hs).trans h2, by rw [P2070.SR.moves hr, P2070.SR.moves hs, h3], (Q.addr hi hi' hj hj').2 h4, (key h1 h2 h3 h4).1 h5⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    rw [P2070.SR.chunk hr] at h1; rw [P2070.SR.chunk hs] at h2; rw [P2070.SR.moves hr, P2070.SR.moves hs] at h3
    have h4 := (Q.addr hi hi' hj hj').1 h4
    exact ⟨h1, h2, h3, h4, (key h1 h2 h3 h4).2 h5⟩

/-- Ends of two slices of one ring have the same order. -/
theorem slice_le {i j : ℕ} {r r' s s' : MosaicRequest} (hi : (rq c)[i]? = some r) (hi' : (rq c')[i]? = some r') (hj : (rq c)[j]? = some s) (hj' : (rq c')[j]? = some s') (M : Mates c P m x i j r s) :
    ((pc c x P m i r).outerStart ≤ (pc c x P m j s).outerStop ↔ (pc c' y P' m' i r').outerStart ≤ (pc c' y P' m' j s').outerStop) ∧
    ((pc c x P m i r).outerStop ≤ (pc c x P m j s).outerStart ↔ (pc c' y P' m' i r').outerStop ≤ (pc c' y P' m' j s').outerStart) ∧
    ((pc c x P m i r).outerStop ≤ (pc c x P m j s).outerStop ↔ (pc c' y P' m' i r').outerStop ≤ (pc c' y P' m' j s').outerStop) := by
  have h := Q.clock.slices i j r s hi hj M.chunk M.chunk' M.moves M.address (by rw [st_first hi, st_first hj]; exact M.first)
  have h1 := h false true
  have h2 := h true false
  have h3 := h true true
  rw [st_slice _ hi, st_slice _ hi', st_slice _ hj, st_slice _ hj'] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- A slice of x is not empty and lies in its ring. -/
theorem slice_x {i : ℕ} {r : MosaicRequest} (hi : (rq c)[i]? = some r) (hC : r.isChunk = true) :
    (pc c x P m i r).outerStart < (pc c x P m i r).outerStop ∧ (pc c x P m i r).outerStop ≤ ringOf (pc c x P m i r) := by
  have hv := Q.adm.valid i r hi
  rcases chunk_cases hC with h | ⟨t, u, rfl⟩
  · obtain ⟨e, s, runs, -, h1, h2, h3⟩ := ring_face hi h (Q.jump_x hi (ring_jump h).1)
    obtain ⟨-, e', -, s', runs', -, -, -, h1', -, h2', h4, h5, -⟩ := ring_read h hv
    obtain rfl := List.singleton_inj.1 (h1.symm.trans h1')
    cases h2.symm.trans h2'
    exact ⟨h4, h3.symm ▸ h5⟩
  · rw [ring_central]
    exact ⟨hv.2.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.2⟩

/-- **The rings of x are full.** -/
theorem full_x {i : ℕ} {r : MosaicRequest} (hi : (rq c)[i]? = some r) (hC : r.isChunk = true) : ∀ o < ringOf (pc c x P m i r), ∃ j s, (rq c)[j]? = some s ∧ Mates c P m x i j r s ∧
    (pc c x P m j s).outerStart ≤ o ∧ o < (pc c x P m j s).outerStop := by
  intro o ho
  rcases chunk_cases hC with h | ⟨t, u, rfl⟩
  · obtain ⟨e, s, runs, h0, h1, h2, h3⟩ := ring_face hi h (Q.jump_x hi (ring_jump h).1)
    obtain ⟨j, r', hj, h4, h5, h6, h7, h8⟩ := ring_full Q.adm (mem_rings.2 ⟨r, hi, h, rfl⟩) (by rw [firstAt_eq hi]; exact h0) h2 (h3 ▸ ho)
    rw [firstAt_eq hi, firstAt_eq hj] at h6
    exact ⟨j, r', hj, ⟨hC, (ring_moves h4).2, by rw [(ring_moves h).1, (ring_moves h4).1], h5.symm, h6.symm⟩, h7, h8⟩
  · rw [ring_central] at ho
    obtain ⟨d, hd⟩ := Q.st.caller Q.redx
    obtain ⟨pair, hp⟩ := cut_of hd
    obtain ⟨k, hk⟩ := (central_panel hp).2.2.1 o ho
    obtain ⟨j, hj, h1⟩ := central_full Q.adm hp k
    obtain ⟨t', u', hj⟩ := mem_centrals.1 hj
    rw [span_eq hj, hk, Finset.mem_Ico] at h1
    exact ⟨j, _, hj, ⟨rfl, rfl, rfl, rfl, rfl⟩, h1.1, h1.2⟩

/-- Two different slices of one ring do not meet in x. -/
theorem apart_x {i j : ℕ} {r s : MosaicRequest} (hi : (rq c)[i]? = some r) (hj : (rq c)[j]? = some s) (hij : i ≠ j) (M : Mates c P m x i j r s) :
    (pc c x P m i r).outerStop ≤ (pc c x P m j s).outerStart ∨ (pc c x P m j s).outerStop ≤ (pc c x P m i r).outerStart := by
  rcases chunk_cases M.chunk with h | ⟨t, u, rfl⟩ <;> rcases chunk_cases M.chunk' with h' | ⟨t', u', rfl⟩
  · exact ((compete Q.adm.toFine hi h hj M.address.symm hij.symm).2.2 h' M.first.symm)
  · exact absurd (M.moves.symm.trans (ring_moves h).1) Bool.false_ne_true
  · exact absurd (M.moves.trans (ring_moves h').1) Bool.false_ne_true
  · have hs := Q.adm.separate i _ j _ hi hj hij
    unfold MosaicPiece.Separate at hs
    rw [pc_request, pc_request] at hs
    exact hs

theorem ends_y {i : ℕ} {r r' : MosaicRequest} (hi : (rq c)[i]? = some r) (hi' : (rq c')[i]? = some r') (hC : r.isChunk = true) :
    ((pc c x P m i r).outerStart = 0 ↔ (pc c' y P' m' i r').outerStart = 0) ∧
    ((pc c x P m i r).outerStop = ringOf (pc c x P m i r) ↔ (pc c' y P' m' i r').outerStop = ringOf (pc c' y P' m' i r')) := by
  have h1 := (Q.clock.ends i r false hi hC).1
  have h2 := (Q.clock.ends i r true hi hC).2
  rw [st_slice _ hi, st_slice _ hi'] at h1 h2
  rw [st_ring hi, st_ring hi'] at h2
  exact ⟨h1, h2⟩

/-- A slice of x which ends at the end of its ring. -/
theorem last_x {i : ℕ} {r : MosaicRequest} (hi : (rq c)[i]? = some r) (hC : r.isChunk = true) :
    ∃ j s, (rq c)[j]? = some s ∧ Mates c P m x i j r s ∧ (pc c x P m j s).outerStop = ringOf (pc c x P m j s) := by
  obtain ⟨h1, h2⟩ := Q.slice_x hi hC
  obtain ⟨j, s, hj, M, -, h4⟩ := Q.full_x hi hC (ringOf (pc c x P m i r) - 1) (by omega)
  refine ⟨j, s, hj, M, ?_⟩
  have h5 := (Q.slice_x hj M.chunk').2
  have h6 := Q.ring_same hi hj M
  omega

/-- A slice of y is not empty and lies in its ring. -/
theorem slice_y {i : ℕ} {r r' : MosaicRequest} (hi : (rq c)[i]? = some r) (hi' : (rq c')[i]? = some r') (hC : r.isChunk = true) :
    (pc c' y P' m' i r').outerStart < (pc c' y P' m' i r').outerStop ∧ (pc c' y P' m' i r').outerStop ≤ ringOf (pc c' y P' m' i r') := by
  constructor
  · have h := (Q.slice_x hi hC).1
    have h1 := (Q.slice_le hi hi' hi hi' ⟨hC, hC, rfl, rfl, rfl⟩).2.1
    omega
  · obtain ⟨j, s, hj, M, h1⟩ := Q.last_x hi hC
    obtain ⟨s', hj', -⟩ := P2070.form_get Q.form hj
    have h2 := (Q.ends_y hj hj' M.chunk').2.1 h1
    have h3 := (Q.slice_le hi hi' hj hj' M).2.2.1 (by rw [h1, ← Q.ring_same hi hj M]; exact (Q.slice_x hi hC).2)
    rw [Q.ring_same_y hi hj hi' hj' ((Q.mates hi hi' hj hj').1 M), ← h2]
    exact h3

/-- **The rings of y are full.** -/
theorem full_y {i : ℕ} {r r' : MosaicRequest} (hi : (rq c)[i]? = some r) (hi' : (rq c')[i]? = some r') (hC : r.isChunk = true) : ∀ o < ringOf (pc c' y P' m' i r'),
    ∃ j s', (rq c')[j]? = some s' ∧ Mates c' P' m' y i j r' s' ∧ (pc c' y P' m' j s').outerStart ≤ o ∧ o < (pc c' y P' m' j s').outerStop := by
  let K : ℕ → Prop := fun j => ∃ s s', (rq c)[j]? = some s ∧ (rq c')[j]? = some s' ∧ Mates c P m x i j r s
  have key := P1983.chain_full (K := K) (R := ringOf (pc c' y P' m' i r'))
    (lo := fun j => (((rq c')[j]?).map fun r => (pc c' y P' m' j r).outerStart).getD 0)
    (hi := fun j => (((rq c')[j]?).map fun r => (pc c' y P' m' j r).outerStop).getD 0) ?_ ?_ ?_
  · intro o ho
    obtain ⟨j, ⟨s, s', hj, hj', M⟩, h1, h2⟩ := key o ho
    simp only [hj', Option.map_some, Option.getD_some] at h1 h2
    exact ⟨j, s', hj', (Q.mates hi hi' hj hj').1 M, h1, h2⟩
  · rintro j ⟨s, s', hj, hj', M⟩
    simp only [hj', Option.map_some, Option.getD_some]
    exact (Q.slice_y hj hj' M.chunk').1
  · rintro j ⟨s, s', hj, hj', M⟩
    simp only [hj', Option.map_some, Option.getD_some]
    by_cases h0 : (pc c x P m j s).outerStart = 0
    · exact .inl ((Q.ends_y hj hj' M.chunk').1.1 h0)
    right
    obtain ⟨h1, h2⟩ := Q.slice_x hj M.chunk'
    obtain ⟨k, u, hk, N, h3, h4⟩ := Q.full_x hj M.chunk' ((pc c x P m j s).outerStart - 1) (by omega)
    obtain ⟨u', hk', -⟩ := P2070.form_get Q.form hk
    have hne : j ≠ k := by
      rintro rfl
      cases hj.symm.trans hk
      omega
    have h5 : (pc c x P m k u).outerStop = (pc c x P m j s).outerStart := by
      rcases Q.apart_x hj hk hne N with h | h <;> omega
    refine ⟨k, ⟨u, u', hk, hk', ⟨hC, N.chunk', M.moves.trans N.moves, M.address.trans N.address, M.first.trans N.first⟩⟩, ?_⟩
    simp only [hk', Option.map_some, Option.getD_some]
    have N' : Mates c P m x k j u s := ⟨N.chunk', N.chunk, N.moves.symm, N.address.symm, N.first.symm⟩
    exact le_antisymm ((Q.slice_le hk hk' hj hj' N').2.1.1 h5.le) ((Q.slice_le hj hj' hk hk' N).1.1 h5.ge)
  · obtain ⟨j, s, hj, M, h1⟩ := Q.last_x hi hC
    obtain ⟨s', hj', -⟩ := P2070.form_get Q.form hj
    refine ⟨j, ⟨s, s', hj, hj', M⟩, ?_⟩
    simp only [hj', Option.map_some, Option.getD_some]
    rw [(Q.ends_y hj hj' M.chunk').2.1 h1, Q.ring_same_y hi hj hi' hj' ((Q.mates hi hi' hj hj').1 M)]

end Pair
end CriticalFK.P2112
