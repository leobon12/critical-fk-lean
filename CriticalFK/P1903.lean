import CriticalFK.P1862Plan
import CriticalFK.P1904Law
import CriticalFK.P229Match
import CriticalFK.P201Loops
import CriticalFK.P221FanInput
import CriticalFK.P1719Main
import CriticalFK.P472Set

/-! P1903: **`P1862.Gap4`**. A disk which a branch of a fresh disk cuts off is a proper part of the disk; a cell of the full layer lies inside or
outside of it; if they are equal, then the jump is positive. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint Metric
open scoped Classical NNReal ENNReal
namespace CriticalFK.P1903
open P211 P212 P1862
open S10 hiding rationalPoint
open S05 hiding D
open P112 (Marks)

variable {d : S04.DiskState} {c : ℝ} {x : ℂ} {y : ℕ → ℂ} {h : Fld dWin}

/-- A born region is a proper part of the disk: the target component is outside of it. -/
theorem born_proper {d : MarkedD} {g : Geometry} (hd : Marks d) (hg : P106.Gen g) {C : Set ℂ} {s : ℝ≥0} (B : Born d g C s) :
    C ⊆ ball 0 1 ∧ C ≠ ball 0 1 := by
  refine ⟨fun w hw => (P112.comp_sub B.comp hw).1, fun e => ?_⟩
  obtain ⟨z, hz, -⟩ := target_close hd hg.tame s one_pos
  exact disjoint_left.1 B.after (e ▸ (target_off hd hg.tame s hz).1) hz

/-- A born region is off the found set. -/
theorem born_off (X : Ctx d c x y h) {j : ℕ} {C : Set ℂ} {s : ℝ≥0} (B : Born ((d, x), y j) (geo c x (y j) h) C s) :
    C ⊆ D \ FS c x y h j := by
  have hC1 := P112.comp_sub B.comp
  refine fun w hw => ⟨(hC1 hw).1, fun k => ?_⟩
  rw [FS, (X.tour j).found] at k
  rcases k with rfl | ⟨t, rfl⟩
  · have h1 := mem_ball_zero_iff.1 (hC1 hw).1
    have h2 : ‖y j‖ = 1 := (X.mark j).2.1
    linarith
  · rcases le_total t s with ht | ht
    · exact (hC1 hw).2 ⟨t, ⟨zero_le, ht⟩, rfl⟩
    · exact no_return (X.mark j) (X.gen j) ht (P112.comp_open (P104.trace_closed (X.gen j).tame s) B.comp) B.after hw

/-- A born region is the piece of each of its points. -/
theorem born_piece (X : Ctx d c x y h) {j : ℕ} {C : Set ℂ} {s : ℝ≥0} (B : Born ((d, x), y j) (geo c x (y j) h) C s) {z : ℂ} (hz : z ∈ C) :
    piece (FS c x y h j) z = C := by
  have hoff := born_off X B
  refine Subset.antisymm (P112.comp_max B.comp (piece_conn _ _) (fun w hw => ?_) (mem_connectedComponentIn (hoff hz)) hz)
    (piece_max (P112.comp_conn B.comp) hz hoff)
  have h1 := piece_sub _ _ hw
  refine ⟨h1.1, ?_⟩
  rintro ⟨t, -, rfl⟩
  exact h1.2 (by rw [FS, (X.tour j).found]; exact Or.inr ⟨t, rfl⟩)

/-- A cell which is a piece off the found set of a line has its rim on a loop which the line meets. -/
theorem cell_met (X : Ctx d c x y h) {j n : ℕ} (hn : CellIndex dWin (fullLayer dWin c h) n) {z : ℂ}
    (hz : z ∈ points (cell dWin (fullLayer dWin c h) n)) (e : piece (FS c x y h j) z = points (cell dWin (fullLayer dWin c h) n)) :
    n ∈ metLoops dWin (fullLayer dWin c h) (branch dWin c (pt x) (pt (y j)) h).trace := by
  set V := points (cell dWin (fullLayer dWin c h) n) with hV
  have hin : closure V ⊆ D := X.loops.ins n hn
  obtain ⟨w, hw⟩ : (frontier V).Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro k
    have h1 : IsClopen V := ⟨closure_subset_iff_isClosed.1 (by rw [closure_eq_self_union_frontier, k, union_empty]),
      (cell dWin (fullLayer dWin c h) n).isOpen⟩
    rcases isClopen_iff.1 h1 with h3 | h3
    · rw [h3] at hz; exact hz
    · have h4 : (2 : ℂ) ∈ D := hin (subset_closure (h3 ▸ mem_univ _))
      have := mem_ball_zero_iff.1 h4
      norm_num at this
  have h1 : w ∈ FS c x y h j := frontier_piece (X.tour j).found_closed (z₀ := z) (by rw [e]; exact hw) (hin (frontier_subset_closure hw))
  rcases h1 with h1 | h1
  · exact ⟨hn, _, ⟨w, hw, rfl⟩, h1⟩
  · obtain ⟨m, hm, h1⟩ := mem_iUnion₂.1 h1
    by_cases hmn : n = m
    · rw [hmn]; exact hm
    · exact absurd (frontier_subset_closure h1) (disjoint_left.1 (X.loops.dis n m hn hm.1 hmn) (frontier_subset_closure hw))

/-- One sample. -/
theorem kept (X : Ctx d c x y h) (hM : ∀ j, S07.MatchedJumps (br (d, x, y) c h j)) :
    (∀ j e k, Piece (d, x, y) c h j e k → S10.childDomain k ⊆ ball 0 1 ∧ S10.childDomain k ≠ ball 0 1) ∧ CellsKept (d, x, y) c h := by
  refine ⟨fun j e k hk => ?_, fun i hi j e k hk => ?_⟩ <;> obtain ⟨n, hn, -⟩ := P229.component_mem hk.2 <;>
    obtain ⟨s, B, hp⟩ := off_born (X.mark j) (X.gen j) hn
  · exact born_proper (X.mark j) (X.gen j) B
  · have hfree := cell_free (X.on j) X.loops hi
    refine ⟨?_, fun he => ?_⟩
    · by_cases hd : Disjoint (points (cell dWin (fullLayer dWin c h) i)) (childDomain k)
      · exact Or.inr hd
      · obtain ⟨z, hz, hz'⟩ := not_disjoint_iff.1 hd
        refine Or.inl ?_
        rw [← born_piece X B hz']
        exact piece_max (P211.cell_preconn _ _ _) hz hfree
    · have hz := B.probe
      have e1 := born_piece X B hz
      rw [he] at B hz e1
      have := (X.tour j).loop_birth X.loops (X.mark j) (X.gen j) (cell_met X hi hz e1) B
      exact (P229.component_jump (hM j) hk.2).2.2.1 (hp.trans (decide_eq_true this))

/-- The jumps of all branches of a fresh disk are matched. -/
theorem matched (hx : S44.P5_3_mixed) : OnFresh fun m c h => ∀ j, S07.MatchedJumps (br m c h j) :=
  P1904.branches (q := fun p => S07.MatchedJumps (S07.cutReadout 2 p)) fun _ _ h0 =>
    P475.ae_mixed h0 fun σ hσ => (hx σ hσ).mono fun _ hp => hp.2.2.2.2.1

/-- **`P1862.Gap4`.** -/
theorem Gap4_of (h4 : CriticalFK.S10.P5_7_line) (h6 : CriticalFK.S07.P5_7a) (hx : CriticalFK.S44.P5_3_mixed) : CriticalFK.P1862.Gap4 := by
  intro P hP c
  filter_upwards [fresh_ctx P472.limit4 P201.U6_1a_new P201.U6_2a_full P221.L6_5_closed h4 P1719.critMap h6 P hP c, matched hx P hP c]
    with w a b using kept a.1 b

end CriticalFK.P1903
#print axioms CriticalFK.P1903.Gap4_of
#check (CriticalFK.P1903.Gap4_of : CriticalFK.S10.P5_7_line → CriticalFK.S07.P5_7a → CriticalFK.S44.P5_3_mixed → CriticalFK.P1862.Gap4)
