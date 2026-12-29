import CriticalFK.P2016Read

/-! P2016, copy for the `Scene` without `IsProper` of: P2095: the slices of the twin y, read off the blueprint. -/
noncomputable section
open Set
open scoped Classical BigOperators
namespace CriticalFK.P2016.T2095
open I01 P1402 P1893 P1987
open P1302 (callers childStep entered stopStep codeOf)
open P1752 (pieceOf durOf outerOf sweepSet)
open P1598 (rq pc sI sR sw s_spec cI cR sl c_spec stepAt codeItem sweepItems restOf termDisk InSweep ringRuns)

variable {c : FiniteChartCode} {P P' : ℝ} {m m' : MosaicMarks} {x y : PalmSample} {k' : RawChartKey c} {B : Blueprint} {W : Views}
  {a : S12.Address} {t u : MosaicTime} {j : ℕ}
variable (S : Scene c P m x P' k' m' B W y) (E : Echo c P m x P' k' m' y) (D : Draft c P' m' y)

section
include S E

/-- The step of y at a designated jump of x. -/
theorem jump_y {r : MosaicRequest} (hj : (rq c)[j]? = some r) (hr : r.isJump = true) : ∃ l e' f,
    designatedStep x P (rq c) m r.address j = some l ∧ designatedStep y P' (rq c) m' r.address j = some (placeOf c P m x k' r.address l) ∧
    (B.sheet r.address).steps[placeOf c P m x k' r.address l]? = some (e'.step, f) ∧
    (mosaicTrace y r.address)[placeOf c P m x k' r.address l]? = some e' ∧ (pc c y P' m' j r).events = [e'] ∧
    ((∃ s j, e'.step = .bridge s j) ∧ P865.isRing r = false ∨ ∃ s runs, e'.step = .face s runs ∧ P865.isRing r = true ∧
        (∀ a ε t u, r = .chunk a ε t u → (P1302.place (pc c y P' m' j r)).2 = runs.length)) := by
  have h1 := P1921.piece_desig (st_x S) hj hr
  obtain ⟨-, -, -, h2, h3, ha⟩ := (st_x S).jump_data hj hr
  have h4 := E.jump _ _ _ h1
  obtain ⟨e', g1, -, -, g4, -, -, g5⟩ := P1983.jump_of hj hr h4
  have hB : ∃ z, (B.sheet r.address).steps[placeOf c P m x k' r.address (pc c x P m j r).first]? = some z := by
    cases hR : P865.isRing r with
    | true =>
      obtain ⟨l, -, s, -, runs', f, q1, -, -, q2, -⟩ := S.drawn.ring j r hj hR
      cases h1.symm.trans q1; exact ⟨_, q2⟩
    | false =>
      obtain ⟨a, ε, rfl⟩ : ∃ a ε, r = .bridge a ε := by
        cases r <;> simp [MosaicRequest.isJump, P865.isRing] at hr hR
        exact ⟨_, _, rfl⟩
      obtain ⟨l, -, s, -, n', f, q1, -, -, q2, -⟩ := S.drawn.bridge j a ε hj
      cases h1.symm.trans q1; exact ⟨_, q2⟩
  obtain ⟨z, hz⟩ := hB
  obtain ⟨e, q1, q2⟩ := step_y S ha (List.getElem?_eq_some_iff.1 hz).1
  cases g1.symm.trans q1
  refine ⟨_, e', _, h1, h4, q2, g1, g4, g5.imp_right ?_⟩
  rintro ⟨s, runs, w1, w2, -, w4⟩
  exact ⟨s, runs, w1, w2, fun a ε t u h => (w4 a ε t u h).2.2⟩

/-- **A slice of y**: its ring has the runs of the key, and it stands behind the slices which lie before it in x. -/
theorem slice_y {r : MosaicRequest} (hj : (rq c)[j]? = some r) (hc : r.isChunk = true) : ∃ (A : Finset ℕ) (runs : List ℕ),
    RingDrawn c P m x k' A runs ∧ j ∈ A ∧ ringRuns (pc c y P' m' j r) = runs ∧
    (pc c y P' m' j r).outerStart = cutOf c P m x k' A j ∧ (pc c y P' m' j r).outerStop = cutOf c P m x k' A j + outerOf c k' j ∧
    (P1752.isCut r = true → (P1302.place (pc c y P' m' j r)).2 = runs.length) ∧
    ((∃ t u, r = .central t u) ∧ A = midRing c ∨
      ∃ l, designatedStep x P (rq c) m r.address j = some l ∧ P865.isRing r = true ∧ A = P1987.ringAt c P m x r.address l) := by
  have hlt := Finset.mem_range.2 (List.getElem?_eq_some_iff.1 hj).1
  rcases P1598.chunk_cases hc with ⟨t, u, rfl⟩ | hr
  · obtain ⟨h1, h2⟩ := E.middle j t u hj
    refine ⟨_, _, S.drawn.middle, Finset.mem_filter.2 ⟨hlt, t, u, hj⟩, (P1598.ring_central ⟨t, u, rfl⟩).trans S.plays.1, h1, h2, fun _ => ?_, .inl ⟨⟨t, u, rfl⟩, rfl⟩⟩
    rw [← S.plays.1, P1598.central_length]; rfl
  · have hR : P865.isRing r = true := by cases r <;> simp_all [MosaicRequest.isJump, MosaicRequest.isChunk, P865.isRing]
    obtain ⟨l, e', f, h1, h2, h3, h4, h5, h6⟩ := jump_y S E hj hr
    obtain ⟨l', -, s, -, runs', f', q1, -, -, q2, q3⟩ := S.drawn.ring j r hj hR
    cases h1.symm.trans q1
    rw [h3] at q2
    have hs : e'.step = .face s runs' := congrArg Prod.fst (Option.some.inj q2)
    obtain ⟨g1, g2⟩ := E.slice j r hj hR _ h1
    refine ⟨_, _, q3, Finset.mem_filter.2 ⟨hlt, r, hj, hR, rfl, h1⟩, ?_, g1, g2, fun hi => ?_, .inr ⟨l, h1, hR, rfl⟩⟩
    · rw [P1598.ring_jump (by rw [P1598.pc_request]; exact hr) h5, hs]
    · rcases h6 with ⟨-, h6⟩ | ⟨s', runs, h6, -, h7⟩
      · rw [hR] at h6; cases h6
      · rw [hs] at h6; cases h6
        cases r <;> simp [P1752.isCut, MosaicRequest.isJump] at hi hr
        exact h7 _ _ _ _ rfl

omit S E in
theorem disc_eq (j : Fin c.key.schema.chunks) : discOf c k' (cI c j) = keyDiscrepancy c k' j := by
  have h := (c_spec j).2.2.1
  unfold discOf
  rw [dite_eq_left (show chunkRank (P1751.requests c) (cI c j) < _ from h ▸ j.isLt)]
  congr 1
  exact Fin.ext h

omit E in
theorem outer_val (j : Fin c.key.schema.chunks) : (outerOf c k' (cI c j) : ℤ) = val c k' (.outer j.val) ∧ 0 < outerOf c k' (cI c j) := by
  obtain ⟨hi, hc, hrk, -⟩ := c_spec j
  have h := S.marked.outer _ _ hi hc
  refine ⟨?_, h⟩
  unfold outerOf at h ⊢
  rw [show chunkRank (P1752.reqs c) (cI c j) = j.val from hrk] at h ⊢
  exact Int.toNat_of_nonneg (by omega)

include D in
/-- **The runs of a slice of y.** -/
theorem runs_y (j : Fin c.key.schema.chunks) : (actualChunkRuns y P' c.key.requests m' j).length = outerOf c k' (cI c j) ∧
    ((actualChunkRuns y P' c.key.requests m' j).sum : ℤ) = outerOf c k' (cI c j) + keyDiscrepancy c k' j ∧
    ((pieceWithChunk (finiteMosaicPieces y P' c.key.requests m') j).map (·.outerCount)).getD 0 = outerOf c k' (cI c j) ∧
    ∀ (b : Fin c.blocks) (i : Fin (compiledLayout c b).chunks.length), (compiledLayout c b).chunks[i] = j →
      actualChunkRuns y P' c.key.requests m' j = (k'.1 b).1.1.2.2 i := by
  obtain ⟨hi, hc, hrk, hp⟩ := c_spec j
  obtain ⟨A, runs, h1, h2, h3, h4, h5, -⟩ := slice_y S E hi hc
  obtain ⟨g1, -, -⟩ := P1598.slice_runs D.1 j
  have e : actualChunkRuns y P' c.key.requests m' j = (runs.drop (cutOf c P m x k' A (cI c j))).take (outerOf c k' (cI c j)) := by
    rw [g1]
    change ((ringRuns (pc c y P' m' (cI c j) (cR c j))).drop (pc c y P' m' (cI c j) (cR c j)).outerStart).take
      ((pc c y P' m' (cI c j) (cR c j)).outerStop - (pc c y P' m' (cI c j) (cR c j)).outerStart) = _
    rw [h3, h4, h5, Nat.add_sub_cancel_left]
  have hcount : ((pieceWithChunk (finiteMosaicPieces y P' c.key.requests m') j).map (·.outerCount)).getD 0 = outerOf c k' (cI c j) := by
    rw [hp y P' m', Option.map_some, Option.getD_some]
    unfold MosaicPiece.outerCount
    rw [h4, h5, Nat.add_sub_cancel_left]
  refine ⟨(P1598.chunk_count _).trans hcount, ?_, hcount, fun b i hb => ?_⟩
  · rw [e, h1.sums _ h2, disc_eq]
  · rw [e]
    exact h1.kept _ h2 b i (by rw [hb]; exact hrk.symm)
end
end CriticalFK.P2016.T2095
