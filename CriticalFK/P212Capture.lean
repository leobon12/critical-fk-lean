import CriticalFK.P212Catch
import CriticalFK.P212Record

/-! P212: the returns are the negative offspring without target intervals; deterministic part. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint Metric
open scoped Classical NNReal ENNReal
namespace CriticalFK.P212
open P211
open S10 hiding rationalPoint
open S05 hiding D
open P112 (Marks)

/-- The geometry of the exploration from `x` to `y`. -/
abbrev geo (c : ℝ) (x y : ℂ) (h : Fld dWin) : Geometry := (S07.signedExploration (c * heightGap) x y h).geometry

/-- What is used of one field with one disk and one list of marks. -/
structure Ctx (d : S04.DiskState) (c : ℝ) (x : ℂ) (y : ℕ → ℂ) (h : Fld dWin) : Prop where
  G : P212.Gen (rootNode dWin c h)
  ret : ReturnContainment dWin c h
  loops : Loops c h
  mark : ∀ j, Marks ((d, x), y j)
  gen : ∀ j, P106.Gen (geo c x (y j) h)
  tour : ∀ j, Tour c h (y j) (geo c x (y j) h) (parentTrace ((d, x), y j) (geo c x (y j) h)) (branch dWin c (pt x) (pt (y j)) h)
  half : ∀ j, ∀ z ∈ D, pt z ∈ (branch dWin c (pt x) (pt (y j)) h).trace → z ∈ (halfLayer dWin c h).trace
  sep : ∀ i j, i ≠ j → TargetSeparation dWin (branch dWin c (pt x) (pt (y i)) h) (branch dWin c (pt x) (pt (y j)) h)
  raw : ∀ j, (branch dWin c (pt x) (pt (y j)) h).Simple ∧ (branch dWin c (pt x) (pt (y j)) h).start = pt x ∧
    (branch dWin c (pt x) (pt (y j)) h).finish = pt (y j) ∧ (branch dWin c (pt x) (pt (y j)) h).trace ⊆ closure disc
  stab : CompactStabilization d c x y h
  cut : ∀ j, ∀ z ∈ D, pt z ∈ (branch dWin c (pt x) (pt (y j)) h).trace →
    ∃ u : S07.Occurrence (S07.branchPath (fullFanBranch d c x (y j) h)),
      S07.occurrenceImage (fullFanBranch d c x (y j) h) u = z

variable {d : S04.DiskState} {c : ℝ} {x : ℂ} {y : ℕ → ℂ} {h : Fld dWin}

/-- The found set of the line number `j`. -/
abbrev FS (c : ℝ) (x : ℂ) (y : ℕ → ℂ) (h : Fld dWin) (j : ℕ) : Set ℂ := P212.found c h (branch dWin c (pt x) (pt (y j)) h)

theorem Ctx.on (X : Ctx d c x y h) (j : ℕ) : OnLayer c h (branch dWin c (pt x) (pt (y j)) h) :=
  ⟨(X.raw j).2.2.2, fun z hz hp => half_sub_full (N := rootNode dWin c h) X.G.nice.5 (X.half j z hz hp)⟩

/-- The tested set is the union of the found sets. -/
theorem Ctx.tested (X : Ctx d c x y h) (n : ℕ) :
    testedFullTrace d c x y h n = frontier D ∪ ⋃ k ∈ Finset.range n, FS c x y h k := by
  have hcl : IsClosed (frontier D ∪ ⋃ k ∈ Finset.range n, FS c x y h k) :=
    isClosed_frontier.union (isClosed_biUnion_finset fun k _ => (X.tour k).found_closed)
  rw [← hcl.closure_eq]
  unfold testedFullTrace
  congr 1
  have key : ∀ k, FS c x y h k = insert (y k) (range (fullFanBranch d c x (y k) h).exploration.geometry.full) :=
    fun k => (X.tour k).found
  apply Subset.antisymm
  · refine union_subset_union_right _ (iUnion₂_mono fun k _ => ?_)
    rw [key]; exact subset_insert _ _
  · rintro z (hz | hz)
    · exact Or.inl hz
    · obtain ⟨k, hk, hz⟩ := mem_iUnion₂.1 hz
      rw [key] at hz
      rcases hz with rfl | hz
      · refine Or.inl ?_
        have h1 : ‖y k‖ = 1 := (X.mark k).2.1
        rw [frontier_D, mem_sphere_zero_iff_norm]; exact h1
      · exact Or.inr (mem_iUnion₂.2 ⟨k, hk, hz⟩)

theorem Ctx.tested_sub (X : Ctx d c x y h) (n : ℕ) : testedFullTrace d c x y h n ⊆ drawnHalfLayers dWin c h 2 := by
  rw [X.tested]
  refine union_subset ?_ (iUnion₂_subset fun k _ => found_drawn X.G (X.half k) (X.raw k).2.2.2)
  rw [drawn_two X.G.nice.1]
  exact subset_union_left.trans subset_closure

theorem Ctx.fs_sub (X : Ctx d c x y h) (j : ℕ) : FS c x y h j ⊆ drawnHalfLayers dWin c h 2 :=
  found_drawn X.G (X.half j) (X.raw j).2.2.2

theorem fr_off {z : ℂ} (hz : z ∈ D) : z ∉ frontier D := fun k => k.2 (by
  rw [show interior D = D from isOpen_ball.interior_eq]; exact hz)

/-- **Finite capture.** -/
theorem Ctx.capture (X : Ctx d c x y h) : FiniteCapture d c x y h := by
  intro a ha hR
  obtain ⟨j', i', hj', hi', hm, hw⟩ := return_two X.G ha hR
  rw [hw]
  set W := points (ch (ch (rootNode dWin c h) j') i').domain with hWd
  have hWo : IsOpen W := (ch (ch (rootNode dWin c h) j') i').domain.isOpen
  have hWp : IsPreconnected W := P211.cell_preconn _ _ _
  have hWin : closure W ⊆ D := grand_inside X.G X.ret hj' hi'
  have hWoff : W ⊆ D \ drawnHalfLayers dWin c h 2 := grand_off X.G
  obtain ⟨z, hz⟩ : W.Nonempty := ⟨_, cell_nonempty hi'⟩
  have hbd : Bornology.IsBounded W := (isBounded_ball : Bornology.IsBounded (ball (0 : ℂ) 1)).subset (subset_closure.trans hWin)
  have hfr : frontier W ⊆ drawnHalfLayers dWin c h 2 := by
    rw [drawn_two X.G.nice.1]
    exact fun w hw => subset_closure (Or.inr (Or.inr (mem_iUnion₂.2 ⟨j', hj',
      frontier_cell (X.G.child j' hj').1.1.A.frontier i' hw⟩)))
  obtain ⟨N₀, hN₀⟩ := X.stab _ hbd.isCompact_closure hWin
  set N := max N₀ 1 with hN
  have hfrN : frontier W ⊆ ⋃ k ∈ Finset.range N, FS c x y h k := by
    intro w hw
    have h1 : w ∈ testedFullTrace d c x y h N ∩ closure W := by
      rw [hN₀ N (le_max_left _ _)]; exact ⟨hfr hw, frontier_subset_closure hw⟩
    have h2 := h1.1
    rw [X.tested] at h2
    exact h2.resolve_left (fr_off (hWin h1.2))
  have hoffj : ∀ j, W ⊆ D \ FS c x y h j := fun j w hw => ⟨(hWoff hw).1, fun k => (hWoff hw).2 (X.fs_sub j k)⟩
  obtain ⟨j, hjN, hpj⟩ := piece_one (R := FS c x y h)
    (fun i j hij => apart_found (X.on i) (X.on j) X.loops (X.sep i j hij)) (hWoff hz).1
    (lt_of_lt_of_le one_pos (le_max_right N₀ 1)) fun j _ => (hoffj j hz).2
  have hpW : piece (FS c x y h j) z = W := by
    rw [hpj]
    refine piece_eq hWp hWo (fun w hw => ⟨(hWoff hw).1, fun k => ?_⟩) hfrN hz
    obtain ⟨k, -, h1⟩ := mem_iUnion₂.1 k
    exact (hoffj k hw).2 h1
  obtain ⟨s, B⟩ := (X.tour j).born (X.mark j) (X.gen j) (hoffj j hz) (by rw [hpW]; exact hWin)
  have hroot := (X.tour j).root_line X.loops (X.mark j) (X.gen j) (hoffj j hz) B
  have hneg : ¬ isPositiveBirth (geo c x (y j) h) s := fun k => by
    obtain ⟨n, hn, e⟩ := (X.tour j).positive X.loops (X.on j) (X.mark j) (X.gen j) (hoffj j hz) B k
    exact return_ne_loop X.G hj' hi' hm hn.1 (hpW.symm.trans e)
  have hrc := B.root_mem (X.mark j) (X.gen j)
  rw [hpW] at B hrc
  obtain ⟨i, b, hb, hdom, hbr, hbp⟩ := B.off (X.mark j) (X.gen j)
  have hun : ∀ n, Untouched d c x y h n b := fun n => ⟨by rw [hbp]; exact decide_eq_false hneg, by
    rw [hdom]; exact disjoint_left.2 fun w hw k => (hWoff hw).2 (X.tested_sub n k)⟩
  have hem : originalTargets x (childDomain b) = ∅ := by
    rw [hdom]; exact no_arc (X.mark 0).1 hWin
  have hb' : (fullFanBranch d c x (y j) h).exploration.offspring i = some b := hb
  refine ⟨N, j, i, hjN, b, hb', hdom, hun N, hem, ?_⟩
  obtain ⟨R, hR1, hR2⟩ := exists_record hb' (by
    rw [hbr]; exact X.cut j _ (hWin hrc) hroot) hem
  exact ⟨R, hR1, hR2, fun n _ => hun n⟩

/-- **Every negative offspring without target intervals is a return.** -/
theorem Ctx.converse (X : Ctx d c x y h) : CapturedConversely d c x y h := by
  intro j i b hb hneg hem
  obtain ⟨s, B, hbp⟩ := off_born (X.mark j) (X.gen j) hb
  set C := childDomain b with hCd
  have hC1 := P112.comp_sub B.comp
  have hCo : IsOpen C := P112.comp_open (P104.trace_closed (X.gen j).tame s) B.comp
  have hCp : IsPreconnected C := P112.comp_conn B.comp
  set z := rationalPoint (firstProbe C) with hz
  have hzC : z ∈ C := B.probe
  have hoffj : C ⊆ D \ FS c x y h j := by
    refine fun w hw => ⟨(hC1 hw).1, fun k => ?_⟩
    rw [FS, (X.tour j).found] at k
    rcases k with rfl | ⟨t, rfl⟩
    · have h1 := mem_ball_zero_iff.1 (hC1 hw).1
      have h2 : ‖y j‖ = 1 := (X.mark j).2.1
      linarith
    · rcases le_total t s with ht | ht
      · exact (hC1 hw).2 ⟨t, ⟨zero_le, ht⟩, rfl⟩
      · exact no_return (X.mark j) (X.gen j) ht hCo B.after hw
  have hpC : piece (FS c x y h j) z = C := by
    refine Subset.antisymm (P112.comp_max B.comp (piece_conn _ _) (fun w hw => ?_) (mem_connectedComponentIn (hoffj hzC)) hzC)
      (piece_max hCp hzC hoffj)
    have h1 := piece_sub _ _ hw
    refine ⟨h1.1, ?_⟩
    rintro ⟨t, -, rfl⟩
    exact h1.2 (by rw [FS, (X.tour j).found]; exact Or.inr ⟨t, rfl⟩)
  have hoff : ∀ k, Disjoint C (FS c x y h k) := by
    intro k
    by_cases e : k = j
    · subst e; exact disjoint_left.2 fun w hw => (hoffj hw).2
    · by_contra hnd
      obtain ⟨v, hv, r, hr, hsub⟩ := (X.tour j).enter X.loops (X.on k) (X.on j) (X.sep k j e) (X.raw k).1
        (X.mark k).2.1 (X.raw k).2.2.1 (z₀ := z) (by rw [hpC]; exact hnd)
      rw [hpC] at hsub
      exact (arc_of_ball (X.mark 0).1 hv hr (fun w hw => (hC1 hw).1) hsub).ne_empty hem
  have hdr : C ⊆ D \ drawnHalfLayers dWin c h 2 := by
    refine fun w hw => ⟨(hC1 hw).1, fun k => ?_⟩
    obtain ⟨N, hN⟩ := X.stab {w} isCompact_singleton (singleton_subset_iff.2 (hC1 hw).1)
    have h1 : w ∈ testedFullTrace d c x y h N ∩ {w} := by rw [hN N le_rfl]; exact ⟨k, rfl⟩
    have h2 := h1.1
    rw [X.tested] at h2
    rcases h2 with h2 | h2
    · exact fr_off (hC1 hw).1 h2
    · obtain ⟨k, -, h2⟩ := mem_iUnion₂.1 h2
      exact disjoint_left.1 (hoff k) hw h2
  obtain ⟨j', i', hj', hi', hsub⟩ := in_grand X.G hCp ⟨z, hzC⟩ hdr
  set W := points (ch (ch (rootNode dWin c h) j') i').domain with hWd
  have hWoff : W ⊆ D \ drawnHalfLayers dWin c h 2 := grand_off X.G
  have hCW : C = W := by
    refine Subset.antisymm hsub ?_
    rw [← hpC]
    exact piece_max (P211.cell_preconn _ _ _) (hsub hzC) fun w hw => ⟨(hWoff hw).1, fun k => (hWoff hw).2 (X.fs_sub j k)⟩
  have hWin : closure W ⊆ D := grand_inside X.G X.ret hj' hi'
  have hm : (ch (ch (rootNode dWin c h) j') i').mean = c := by
    by_contra hm
    obtain ⟨n, hn, e⟩ := term_cell (N := rootNode dWin c h) X.G.nice.5 X.G.two' hj' hi' hm
    have e' : W = points (cell dWin (fullLayer dWin c h) n) := congrArg points e
    have hmet : n ∈ metLoops dWin (fullLayer dWin c h) (branch dWin c (pt x) (pt (y j)) h).trace := by
      obtain ⟨w, hw⟩ : (frontier W).Nonempty := by
        rw [nonempty_iff_ne_empty]
        intro k
        have h1 : IsClopen W := ⟨closure_subset_iff_isClosed.1 (by
          rw [closure_eq_self_union_frontier, k, union_empty]), (ch (ch (rootNode dWin c h) j') i').domain.isOpen⟩
        rcases isClopen_iff.1 h1 with h3 | h3
        · have h4 := hsub hzC
          rw [h3] at h4; exact h4
        · have h4 : (2 : ℂ) ∈ D := (hWoff (h3 ▸ mem_univ _)).1
          have := mem_ball_zero_iff.1 h4
          norm_num at this
      have h1 : w ∈ FS c x y h j := frontier_piece (X.tour j).found_closed (z₀ := z) (by rw [hpC, hCW]; exact hw)
        (hWin (frontier_subset_closure hw))
      have hw' : w ∈ frontier (points (cell dWin (fullLayer dWin c h) n)) := e' ▸ hw
      rcases h1 with h1 | h1
      · exact ⟨hn, _, ⟨w, hw', rfl⟩, h1⟩
      · obtain ⟨m, hm', h1⟩ := mem_iUnion₂.1 h1
        by_cases hmn : n = m
        · rw [hmn]; exact hm'
        · exact absurd (frontier_subset_closure h1) (disjoint_left.1 (X.loops.dis n m hn hm'.1 hmn) (frontier_subset_closure hw'))
    have B' := B
    rw [hCW, e'] at B'
    have := (X.tour j).loop_birth X.loops (X.mark j) (X.gen j) hmet B'
    rw [hbp, decide_eq_true this] at hneg
    exact Bool.noConfusion hneg
  have hword := word_two X.G hj' hi' hm
  refine ⟨[j', i'], rfl, ⟨by simp, ⟨1, rfl⟩, by rw [hword]; rfl, by rw [hword]; exact hm⟩, by rw [hword]; exact hCW,
    fun n _ => ⟨hneg, disjoint_left.2 fun w hw k => (hdr hw).2 (X.tested_sub n k)⟩⟩

end CriticalFK.P212
