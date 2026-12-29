import CriticalFK.P1903

/-! P2072, on a fresh disk. A connected open set E which misses the half-layer, and which contains every loop with its rim as soon as it meets the inside
of the loop, lies inside or outside of every disk which a branch cuts off; if it lies inside, then the jump is not positive (`Whole`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint Metric
open scoped Classical NNReal ENNReal
namespace CriticalFK.P2072
open P211 P212 P1862
open S10 hiding rationalPoint
open S05 hiding D

/-- What is used of a fresh disk. -/
structure Whole (m : MarkSample) (c : ℝ) (h : Fld dWin) : Prop where
  ins : ∀ i, CellIndex dWin (fullLayer dWin c h) i → closure (points (cell dWin (fullLayer dWin c h) i)) ⊆ ball 0 1
  keep : ∀ E : Set ℂ, IsOpen E → IsPreconnected E → E.Nonempty → E ⊆ ball 0 1 → Disjoint E (halfLayer dWin c h).trace →
    (∀ i, CellIndex dWin (fullLayer dWin c h) i → (points (cell dWin (fullLayer dWin c h) i) ∩ E).Nonempty →
      closure (points (cell dWin (fullLayer dWin c h) i)) ⊆ E) →
    ∀ j e k, Piece m c h j e k → (E ⊆ S10.childDomain k ∨ Disjoint E (S10.childDomain k)) ∧
      (E ⊆ S10.childDomain k → ¬ 0 < S07.sideJump (S07.branchPath (br m c h j)) e.2 e.1)

variable {d : S04.DiskState} {c : ℝ} {x : ℂ} {y : ℕ → ℂ} {h : Fld dWin}

/-- One sample. -/
theorem whole (X : Ctx d c x y h) (hM : ∀ j, S07.MatchedJumps (br (d, x, y) c h j)) : Whole (d, x, y) c h := by
  refine ⟨X.loops.ins, fun E hO hE hne hD hH hL j e k hk => ?_⟩
  obtain ⟨n, hn, -⟩ := P229.component_mem hk.2
  obtain ⟨s, B, hp⟩ := off_born (X.mark j) (X.gen j) hn
  have hoff : E ⊆ D \ FS c x y h j := by
    refine fun w hw => ⟨hD hw, ?_⟩
    rintro (t | t)
    · exact disjoint_left.1 hH hw (X.half j w (hD hw) t)
    · obtain ⟨m, hm, t⟩ := mem_iUnion₂.1 t
      obtain ⟨v, hvE, hv⟩ := mem_closure_iff.1 (frontier_subset_closure t) E hO hw
      have hs := hL m hm.1 ⟨v, hv, hvE⟩
      obtain ⟨-, _, ⟨u, hu, rfl⟩, hut⟩ := hm
      have huE := hs (frontier_subset_closure hu)
      exact disjoint_left.1 hH huE (X.half j u (hD huE) hut)
  refine ⟨?_, fun hs hpos => ?_⟩
  · by_cases hd : Disjoint E (childDomain k)
    · exact Or.inr hd
    · obtain ⟨z, hz, hz'⟩ := not_disjoint_iff.1 hd
      refine Or.inl ?_
      rw [← P1903.born_piece X B hz']
      exact piece_max hE hz hoff
  · obtain ⟨z, hz⟩ := hne
    have e1 := P1903.born_piece X B (hs hz)
    have hb : k.positive = true := (P229.component_jump (hM j) hk.2).2.2.2 hpos
    rw [hp] at hb
    have B' := B
    rw [← e1] at B'
    obtain ⟨i, hi, e2⟩ := (X.tour j).positive X.loops (X.on j) (X.mark j) (X.gen j) (hoff hz) B' (of_decide_eq_true hb)
    rw [e1] at e2
    have hzV : z ∈ points (cell dWin (fullLayer dWin c h) i) := e2 ▸ hs hz
    have h1 := hL i hi.1 ⟨z, hzV, hz⟩
    have h2 : IsClopen (points (cell dWin (fullLayer dWin c h) i)) :=
      ⟨isClosed_of_closure_subset (h1.trans (e2 ▸ hs)), (cell dWin (fullLayer dWin c h) i).isOpen⟩
    rcases isClopen_iff.1 h2 with h3 | h3
    · rw [h3] at hzV; exact hzV
    · have : (2 : ℂ) ∈ D := hD (h1 (subset_closure (h3 ▸ mem_univ _)))
      have := mem_ball_zero_iff.1 this
      norm_num at this

theorem whole_fresh (h4 : CriticalFK.S10.P5_7_line) (h6 : CriticalFK.S07.P5_7a) (hx : CriticalFK.S44.P5_3_mixed) : OnFresh Whole := by
  intro P hP c
  filter_upwards [fresh_ctx P472.limit4 P201.U6_1a_new P201.U6_2a_full P221.L6_5_closed h4 P1719.critMap h6 P hP c, P1903.matched hx P hP c]
    with w a b using whole a.1 b

end CriticalFK.P2072
#print axioms CriticalFK.P2072.whole_fresh
