import CriticalFK.P2243Decode
import CriticalFK.P2128Runs

/-! P2243, Way B: on one scene the reader `decode` finds the head. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P2243
open I01 P1856 P2051 P2138

section scene
variable {S : Scene}

/-- No central slice of the code begins at a mark which is rounded to zero. -/
def Large (S : Scene) : Prop := ∀ lo hi k u, MosaicRequest.central (.mark lo hi k) u ∈ mosaicRequests S.code.key.requests →
  1 ≤ (palmBlue S.real.sample : ℝ) * mosaicTime S.real.marks (.mark lo hi k)

/-- A central slice which begins at the first outer base begins at the marked link. -/
theorem start_time (hF : S.Fit) (hL : Large S) {i : ℕ} {t u} (hi : (mosaicRequests S.code.key.requests)[i]? = some (.central t u))
    (h0 : (readMosaicPiece S.real.sample S.real.scale (mosaicRequests S.code.key.requests) S.real.marks i (.central t u)).outerStart = 0) : t = .start := by
  have hval : ∀ {i r}, (mosaicRequests S.code.key.requests)[i]? = some r →
      (readMosaicPiece S.real.sample S.real.scale (mosaicRequests S.code.key.requests) S.real.marks i r).Valid S.real.scale (mosaicRequests S.code.key.requests) S.real.marks := by
    intro i r h
    exact hF.2.1.2.1 _ (List.mem_of_getElem? (P1159.piece_at h))
  have hv := (hval hi).2.2.2
  rw [P562.readMosaicPiece_request] at hv
  have hlt := hv.2.2.2.2.2.2.1
  have hstop := hv.2.2.2.2.2.2.2
  have hs : (readMosaicPiece S.real.sample S.real.scale (mosaicRequests S.code.key.requests) S.real.marks i (.central t u)).outerStart =
    ⌊(palmBlue S.real.sample : ℝ) * mosaicTime S.real.marks t⌋₊ := rfl
  cases t with
  | start => rfl
  | stop =>
    exfalso
    rw [hs] at h0
    simp only [mosaicTime, mul_one, Nat.floor_natCast] at h0
    omega
  | beforeJump i => simp [MosaicTime.isJumpCut] at hv
  | afterJump i => simp [MosaicTime.isJumpCut] at hv
  | mark lo hi' k =>
    exfalso
    have h1 := Nat.le_floor (by exact_mod_cast hL lo hi' k u (List.mem_of_getElem? hi) : ((1:ℕ):ℝ) ≤ (palmBlue S.real.sample : ℝ) * mosaicTime S.real.marks (.mark lo hi' k))
    rw [hs] at h0
    omega

/-- The chunk in the slot is a slice which begins at the marked link. -/
theorem slot_some (hF : S.Fit) {n : ℕ} (h : headSlot S.code S.block = some n) : ∃ k p, S.piece k = some p ∧ (∃ t u, p.request = .central t u) ∧ p.outerStart = 0 ∧
    p.outerStart < p.outerStop ∧ p.outerStop ≤ palmBlue S.real.sample ∧ (S.data.2.2.1)[n]? = some (p.outerCount,P2128.runsOf p) := by
  unfold headSlot at h
  rw [find_val] at h
  have h' := List.find?_some h
  rw [decide_eq_true_eq] at h'
  obtain ⟨hn, h1⟩ := h'
  simp only [Fin.getElem_fin, decide_eq_true_eq] at h1
  set l := compiledLayout S.code S.block with hl
  have hj : l.chunks[n]? = some l.chunks[n] := List.getElem?_eq_getElem hn
  obtain ⟨i, u, hi, hr⟩ : ∃ i u, (mosaicRequests S.code.key.requests)[i]? = some (.central .start u) ∧
      chunkRank (mosaicRequests S.code.key.requests) i = (l.chunks[n]).val := of_decide_eq_true (List.mem_filter.1 h1).2
  obtain ⟨k, i₁, i₁', m1, -, m3, -, m5, -⟩ := P2128.same_place (e := ⟨S.code,S.block⟩) (e' := ⟨S.code,S.block⟩) hF.1.1 hF.1.1 (same_type (S := S) (S' := S) rfl) hF.2 hF.2 n _ _ hj hj
  obtain rfl : i₁ = i := by
    obtain ⟨s, h4, h5⟩ := P2153.isC_some m3
    have e : chunkRank (mosaicRequests S.code.key.requests) i = chunkRank (mosaicRequests S.code.key.requests) i₁ := hr.trans m5
    rcases lt_trichotomy i i₁ with k | k | k
    · exact absurd e (P2153.rank_lt _ _ hi rfl k).ne
    · exact k.symm
    · exact absurd e (P2153.rank_lt _ _ h4 h5 k).ne'
  have hp : S.piece k = some (readMosaicPiece S.real.sample S.real.scale (mosaicRequests S.code.key.requests) S.real.marks i₁ (.central .start u)) := by
    rw [piece_of (show member S k = some i₁ from m1)]; exact P1159.piece_at hi
  have hv := (P2128.piece_valid hF hp).2.2.2
  rw [P562.readMosaicPiece_request] at hv
  refine ⟨k, _, hp, ⟨_, _, P562.readMosaicPiece_request ..⟩, ?_, hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2, P2128.read_runs hi rfl hj hr.symm rfl⟩
  simp [readMosaicPiece, mosaicTime]

/-- Without a slot the block holds no slice at the first outer base. -/
theorem slot_none (hF : S.Fit) (hL : Large S) (h : headSlot S.code S.block = none) : P2052.head S = 0 := by
  unfold P2052.head
  refine ite_eq_right ?_
  rintro ⟨k, p, hp, ⟨t, u, hr⟩, h0⟩
  cases h1 : member S k with
  | none =>
    unfold Scene.piece blockPiece at hp
    unfold member at h1
    rw [h1] at hp; cases hp
  | some i =>
    have hp' := hp
    rw [piece_of h1] at hp'
    obtain ⟨r, hi, rfl⟩ : ∃ r, (mosaicRequests S.code.key.requests)[i]? = some r ∧ p = readMosaicPiece S.real.sample S.real.scale (mosaicRequests S.code.key.requests) S.real.marks i r := by
      cases h2 : (mosaicRequests S.code.key.requests)[i]? with
      | none => simp [finiteMosaicPieces, List.getElem?_map, List.getElem?_zipIdx, h2] at hp'
      | some r => exact ⟨r, rfl, (Option.some.inj ((P1159.piece_at h2).symm.trans hp')).symm⟩
    rw [P562.readMosaicPiece_request] at hr
    subst hr
    obtain rfl := start_time hF hL hi h0
    obtain ⟨n, c, -, n1, -, n3, -⟩ := P2128.chunk_index hF hF rfl h1 h1 hi rfl
    obtain ⟨hn, hc⟩ := List.getElem?_eq_some_iff.1 n1
    unfold headSlot at h
    rw [Option.map_eq_none_iff, List.find?_eq_none] at h
    refine h ⟨n, hn⟩ (List.mem_finRange _) (decide_eq_true ?_)
    refine List.mem_filter.2 ⟨List.mem_finRange _, decide_eq_true ⟨i, u, hi, ?_⟩⟩
    rw [← n3, ← hc]; rfl

/-- **The reader finds the head.** -/
theorem decode_eq (hF : S.Fit) (hL : Large S) (hu : ∀ q, S.real.sample.2.1.2 q ∈ Ico (0:ℝ) 1) :
    decode (S.data,shownSeeds S.code S.block S.real.sample S.real.scale S.real.marks) = P2052.head S := by
  unfold decode
  have e1 : slotOf (S.data,shownSeeds S.code S.block S.real.sample S.real.scale S.real.marks).1.1 = headSlot S.code S.block := slotOf_number _ _
  rw [e1]
  cases h : headSlot S.code S.block with
  | none => exact (slot_none hF hL h).symm
  | some n =>
    obtain ⟨k, p, hp, ht, h0, h1, h2, h3⟩ := slot_some hF h
    have e2 : P2052.head S = panelHead S.real.sample := ite_eq_left ⟨k, p, hp, ht, h0⟩
    have e3 : rankOf S.data = (blockDisks (actualBlockAtom S.code S.block S.real.sample S.real.scale S.real.marks)).length := (disks_count _ _).symm
    have e4 : firstRun (actualBlockAtom S.code S.block S.real.sample S.real.scale S.real.marks) n = runOf S.data n := run_eq _ _ _
    have e5 : runOf S.data n = P2128.size (centralPanel S.real.sample) 0 - 1 := by
      obtain ⟨t, u, ht⟩ := ht
      have hpan : p.panel = centralPanel S.real.sample := by unfold MosaicPiece.panel; rw [ht]
      obtain ⟨q, hq⟩ : ∃ q, p.outerCount = q + 1 := ⟨p.outerStop - p.outerStart - 1, by unfold MosaicPiece.outerCount; omega⟩
      unfold runOf
      rw [h3]
      simp only [Option.map_some, Option.getD_some, P2128.runsOf]
      rw [hq, List.range_succ_eq_map, h0, hpan]
      rfl
    have hle : panelHead S.real.sample ≤ runOf S.data n := by rw [e5]; exact panel_le _ hF.1.2 (by omega)
    have hv : plainSeeds S.code S.block S.real.sample S.real.scale S.real.marks (rankOf S.data) showKey ∈ Ico (0:ℝ) 1 := by
      have hn : actualBlockDisk S.code S.block S.real.sample S.real.scale S.real.marks (rankOf S.data) = none := by
        unfold actualBlockDisk
        rw [ite_eq_left e3.ge]
      unfold plainSeeds
      rw [hn]
      exact hu _
    change ⌊shownSeeds S.code S.block S.real.sample S.real.scale S.real.marks (rankOf S.data) showKey * ((runOf S.data n : ℝ) + 1)⌋₊ = P2052.head S
    rw [shown_some h, ite_eq_left ⟨e3, rfl⟩, e4, e2]
    exact shift_read hle hv

end scene
end CriticalFK.P2243
