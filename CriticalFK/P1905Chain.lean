import CriticalFK.P1905Line
import CriticalFK.P1905Stay
import CriticalFK.P1862Ctx

/-! P1905, part 4: **no infinite chain**, for one good fresh disk. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint Metric
open scoped Classical NNReal ENNReal
namespace CriticalFK.P1905
open P212 P211 P1862
open S10 hiding rationalPoint
open S05 hiding D
open P112 (Marks)

variable {d : S04.DiskState} {c : ℝ} {x : ℂ} {y : ℕ → ℂ} {h : Fld dWin}

/-- All branches are good samples of the critical cut. -/
def Fulls (d : S04.DiskState) (c : ℝ) (x : ℂ) (y : ℕ → ℂ) (h : Fld dWin) : Prop :=
  ∀ j, ∃ H g, P114.Same (geo c x (y j) h) g ∧ P472.Full4 H ((d, x), y j) g ∧ S07.Polarity (S07.branchPath (S07.cutReadout 2 (((d, x), y j), g)))

/-- The disk which is cut off is a piece off the found set. -/
theorem child_piece (X : Ctx d c x y h) {j i : ℕ} {b : PinchDisk S05.D} (hb : (fullFanBranch d c x (y j) h).exploration.offspring i = some b) :
    childDomain b ⊆ D \ FS c x y h j ∧ ∀ z ∈ childDomain b, piece (FS c x y h j) z = childDomain b := by
  obtain ⟨s, B, -⟩ := off_born (X.mark j) (X.gen j) hb
  set C := childDomain b with hCd
  have hC1 := P112.comp_sub B.comp
  have hCo : IsOpen C := P112.comp_open (P104.trace_closed (X.gen j).tame s) B.comp
  have hCp : IsPreconnected C := P112.comp_conn B.comp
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
  refine ⟨hoffj, fun z hzC => ?_⟩
  refine Subset.antisymm (P112.comp_max B.comp (piece_conn _ _) (fun w hw => ?_) (mem_connectedComponentIn (hoffj hzC)) hzC)
    (piece_max hCp hzC hoffj)
  have h1 := piece_sub _ _ hw
  refine ⟨h1.1, ?_⟩
  rintro ⟨t, -, rfl⟩
  exact h1.2 (by rw [FS, (X.tour j).found]; exact Or.inr ⟨t, rfl⟩)

/-- All loops of the exploration are in the open disk. -/
theorem loops_in (X : Ctx d c x y h) (j : ℕ) {n : ℕ} {a b : ℝ≥0} (e : (geo c x (y j) h).excursion n = some (a, b)) :
    ∀ r ∈ Icc a b, parentTrace ((d, x), y j) (geo c x (y j) h) r ∈ D := by
  intro r hr
  obtain ⟨-, -, k, hk, e'⟩ := (X.tour j).loop n a b e
  exact X.loops.ins k hk.1 (frontier_subset_closure (e' ▸ mem_image_of_mem _ hr))

theorem trace_same {d : MarkedD} {g g' : Geometry} (e : P114.Same g g') : parentTrace d g = parentTrace d g' := by
  funext s; unfold parentTrace; rw [e.full]

section one
variable (X : Ctx d c x y h) (F : Fulls d c x y h) (hy : ∀ i j, i ≠ j → y i ≠ y j)
  {i j : ℕ} {e : ℝ≥0 × S07.Side} {k : PinchDisk S05.D} (hk : Piece (d, x, y) c h j e k)
  (hn : ¬ 0 < S07.sideJump (S07.branchPath (br (d, x, y) c h j)) e.2 e.1)
include X F hy hk hn

/-- **Who stays, enters**: the disk reaches an interval of targets, and the line of a target which stays enters it. -/
theorem stay_meets (hs : Stay (d, x, y) c h j e i) :
    (originalTargets x (childDomain k)).Nonempty ∧ ¬ Disjoint (childDomain k) (FS c x y h i) := by
  obtain ⟨H, g, hg, E, hP⟩ := F j
  have hbr : br (d, x, y) c h j = S07.cutReadout 2 (((d, x), y j), g) := P472.same_run (d := ((d, x), y j)) hg
  obtain ⟨hj, hc⟩ := hk
  obtain ⟨n, hoff, -, -⟩ := P229.component_mem hc
  obtain ⟨o1, o2⟩ := child_piece X (show (fullFanBranch d c x (y j) h).exploration.offspring n = some k from hoff)
  unfold Stay at hs
  rw [hbr] at hj hc hn hs
  have hbet : between (d, x, y) j e.2 i = hgt (d.2.2 : Measure ℂ) (y j) e.2 (y i) := by
    obtain ⟨t, a⟩ := e; cases a <;> rfl
  rw [hbet] at hs
  have hyi : ‖y i‖ = 1 := (X.mark i).2.1
  have hyj : ‖y j‖ = 1 := (X.mark j).2.1
  have hij : i ≠ j := by
    rintro rfl
    obtain ⟨hM, hA⟩ := E.parent_circle
    have h0 : hgt (d.2.2 : Measure ℂ) (y i) e.2 (y i) = 0 := by
      have : K13.arc (d.2.2 : Measure ℂ) (y i) (y i) = 0 := by rw [P1860.arc_turn hM hA, P1860.turn_self hM hA hyi, mul_zero]
      obtain ⟨t, a⟩ := e; cases a <;> exact this
    have h1 := P183.sidePath_nonneg E.env.smp.corner e.2 e.1
    have h2 := hs.1
    rw [h0] at h2; linarith
  obtain ⟨r1, r2⟩ := on_rim E hP hj hn hc hyi (hy i j hij) hs.1 hs.2
  -- the target is off the found set
  have hoffi : y i ∉ FS c x y h j := by
    rw [FS, (X.tour j).found]
    rintro (k | ⟨s, hs⟩)
    · exact hy i j hij k
    · have hD : parentTrace ((d, x), y j) g s ∉ D := by
        rw [← trace_same hg, hs]; intro k
        have := mem_ball_zero_iff.1 k; linarith
      obtain ⟨t, ht, e'⟩ := on_trunk E.env.smp (fun n a b e => by
        rw [← trace_same hg]; exact loops_in X j (by rw [hg.exc]; exact e)) hD
      exact r2 t ht (by rw [e', ← trace_same hg]; exact hs)
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 (X.tour j).found_closed.isOpen_compl (y i) hoffi
  have hsub : ball (y i) r ∩ D ⊆ childDomain k := by
    obtain ⟨z, hz, hzk⟩ := mem_closure_iff.1 r1 _ isOpen_ball (mem_ball_self hr)
    rw [← o2 z hzk]
    exact piece_max ((convex_ball (y i) r).inter (convex_ball 0 1)).isPreconnected ⟨hz, (o1 hzk).1⟩ fun w hw => ⟨hw.2, hb hw.1⟩
  refine ⟨arc_of_ball (X.mark 0).1 hyi hr (fun w hw => (o1 hw).1) hsub, not_disjoint_iff.2 ?_⟩
  obtain ⟨T, hT⟩ := eventually_atTop.1 ((X.tour i).lim.eventually (ball_mem_nhds (y i) hr))
  obtain ⟨u, hu, huD⟩ := leaves (X.mark i) (X.gen i) (lt_add_of_pos_right T one_pos)
  exact ⟨_, hsub ⟨hT u hu.1.le, huD⟩, by rw [FS, (X.tour i).found]; exact Or.inr ⟨u, rfl⟩⟩

/-- **Who enters, stays.** -/
theorem meets_stay (hs : ¬ Disjoint (childDomain k) (FS c x y h i)) : Stay (d, x, y) c h j e i := by
  obtain ⟨H, g, hg, E, hP⟩ := F j
  have hbr : br (d, x, y) c h j = S07.cutReadout 2 (((d, x), y j), g) := P472.same_run (d := ((d, x), y j)) hg
  obtain ⟨hj, hc⟩ := hk
  obtain ⟨n, hoff, -, -⟩ := P229.component_mem hc
  obtain ⟨o1, o2⟩ := child_piece X (show (fullFanBranch d c x (y j) h).exploration.offspring n = some k from hoff)
  have hyi : ‖y i‖ = 1 := (X.mark i).2.1
  have hyj : ‖y j‖ = 1 := (X.mark j).2.1
  have hij : i ≠ j := by
    rintro rfl
    exact hs (disjoint_left.2 fun w hw => (o1 hw).2)
  obtain ⟨z₀, hz₀, -⟩ := not_disjoint_iff.1 hs
  obtain ⟨r, hr, s1, s2⟩ := enter_at (X.tour j) X.loops (X.on i) (X.on j) (X.sep i j hij) (X.raw i).1 hyi (X.raw i).2.2.1 (z₀ := z₀)
    (by rw [o2 z₀ hz₀]; exact hs)
  rw [o2 z₀ hz₀] at s1
  unfold Stay
  rw [hbr] at hj hc hn ⊢
  have hbet : between (d, x, y) j e.2 i = hgt (d.2.2 : Measure ℂ) (y j) e.2 (y i) := by
    obtain ⟨t, a⟩ := e; cases a <;> rfl
  rw [hbet]
  obtain ⟨hM, hA⟩ := E.parent_circle
  -- all points of the circle near the target
  have key : ∀ z ∈ ball (y i) r, ‖z‖ = 1 →
      S07.sidePath (S07.branchPath (S07.cutReadout 2 (((d, x), y j), g))) e.2 e.1 ≤ hgt (d.2.2 : Measure ℂ) (y j) e.2 z ∧
      ∀ s < e.1, hgt (d.2.2 : Measure ℂ) (y j) e.2 z ≤ S07.sidePath (S07.branchPath (S07.cutReadout 2 (((d, x), y j), g))) e.2 s := by
    intro z hz hz1
    have hzF : z ∉ FS c x y h j := disjoint_left.1 s2 hz
    rw [FS, (X.tour j).found] at hzF
    refine rim_height E hP hj hn hc hz1 (fun k => hzF (Or.inl k)) ?_ fun s hs k => hzF (Or.inr ?_)
    · refine closure_mono s1 (isOpen_ball.inter_closure ⟨hz, ?_⟩)
      show z ∈ closure (ball (0 : ℂ) 1)
      rw [closure_ball _ one_ne_zero]; exact mem_closedBall_zero_iff.2 hz1.le
    · rw [E.env.smp.comp_trunk hs, ← trace_same hg] at k
      exact ⟨_, k⟩
  obtain ⟨z₁, b1, z₂, b2, n1, n2, l1, l2⟩ := neighbours hM hA hyj e.2 hyi (hy i j hij) hr
  refine ⟨(key z₁ b1 n1).1.trans_lt l1, l2.trans_le (le_csInf ⟨_, 0, hj.1, rfl⟩ ?_)⟩
  rintro _ ⟨s, hs, rfl⟩
  exact (key z₂ b2 n2).2 s hs

end one

/-- **No infinite chain.** -/
theorem no_chain (X : Ctx d c x y h) (F : Fulls d c x y h) (hy : ∀ i j, i ≠ j → y i ≠ y j) (hU : UncapturedMesh d c x y h) :
    NoChain (d, x, y) c h := by
  intro g e k hyp O hO hne
  by_contra hcon
  push Not at hcon
  have hP := fun l => (hyp l).1
  have hN := fun l => (hyp l).2.1
  have hoff : ∀ l, ∃ n, (fullFanBranch d c x (y (g l)) h).exploration.offspring n = some (k l) := fun l => by
    obtain ⟨n, hn, -⟩ := P229.component_mem (hP l).2; exact ⟨n, hn⟩
  have hst : ∀ l, Stay (d, x, y) c h (g l) (e l) (g (l + 1)) := fun l => by
    rw [(hyp l).2.2.2.2]; exact Nat.sInf_mem (hyp l).2.2.2.1
  have hmin : ∀ l i, ¬ Disjoint (childDomain (k l)) (FS c x y h i) → g (l + 1) ≤ i := fun l i hi => by
    rw [(hyp l).2.2.2.2]; exact Nat.sInf_le (meets_stay X F hy (hP l) (hN l) hi)
  have hself : ∀ l, Disjoint (childDomain (k l)) (FS c x y h (g l)) := fun l => by
    obtain ⟨n, hn⟩ := hoff l
    exact disjoint_left.2 fun w hw => ((child_piece X hn).1 hw).2
  obtain ⟨z, hz⟩ := hne
  -- the disks decrease
  have hnest : ∀ l, childDomain (k (l + 1)) ⊆ childDomain (k l) := by
    intro l
    obtain ⟨n, hn⟩ := hoff l
    obtain ⟨m, hm⟩ := hoff (l + 1)
    have z1 := hcon l hz
    have z2 := hcon (l + 1) hz
    obtain ⟨a1, a2⟩ := child_piece X hn
    obtain ⟨b1, b2⟩ := child_piece X hm
    have hmeet := (stay_meets X F hy (hP l) (hN l) (hst l)).2
    have hgg : g (l + 1) ≠ g l := fun h => hmeet (by rw [h]; exact hself l)
    obtain ⟨A, V, W, hA⟩ := apart_found (X.on (g (l + 1))) (X.on (g l)) X.loops (X.sep _ _ hgg)
    rcases hA.beat (a1 z1).1 (b1 z2).2 (a1 z1).2 with t | t
    · exact absurd (by rwa [a2 z z1] at t) hmeet
    · rw [b2 z z2] at t
      rw [← a2 z z1, ← b2 z z2]
      exact piece_max (piece_conn _ _) (by rw [b2 z z2]; exact z2) fun w hw => by
        rw [b2 z z2] at hw; exact ⟨(b1 hw).1, disjoint_left.1 t hw⟩
  -- the goals increase
  have hinc : ∀ l, g (l + 1) < g (l + 2) := by
    intro l
    have h1 := (stay_meets X F hy (hP (l + 1)) (hN (l + 1)) (hst (l + 1))).2
    refine lt_of_le_of_ne (hmin l _ fun t => h1 (t.mono_left (hnest l))) fun h => h1 ?_
    rw [show l + 1 + 1 = l + 2 from rfl, ← h]; exact hself (l + 1)
  have hge : ∀ l, l ≤ g (l + 1) := fun l => by
    induction l with
    | zero => exact Nat.zero_le _
    | succ l ih => exact ih.trans_lt (hinc l)
  -- the disks are small
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hO z hz
  obtain ⟨N, hN'⟩ := hU r hr
  obtain ⟨n, hn⟩ := hoff (N + 1)
  have hD : childDomain (k (N + 1)) ⊆ D := fun w hw => ((child_piece X hn).1 hw).1
  have hneg : (k (N + 1)).positive = false := by
    obtain ⟨H, g', hg, E, -⟩ := F (g (N + 1))
    have hbr : br (d, x, y) c h (g (N + 1)) = S07.cutReadout 2 (((d, x), y (g (N + 1))), g') := P472.same_run (d := ((d, x), y (g (N + 1)))) hg
    have h1 := (hP (N + 1)).2
    have h2 := hN (N + 1)
    rw [hbr] at h1 h2
    rw [Bool.eq_false_iff]
    exact fun k => h2 ((P229.component_jump E.env.smp.matched h1).2.2.1 k)
  have hunt : Untouched d c x y h (g (N + 2)) (k (N + 1)) := by
    refine ⟨hneg, disjoint_left.2 fun w hw t => ?_⟩
    rw [X.tested] at t
    rcases t with t | t
    · exact fr_off (hD hw) t
    · obtain ⟨i, hi, t⟩ := mem_iUnion₂.1 t
      exact absurd (hmin (N + 1) i (not_disjoint_iff.2 ⟨w, hw, t⟩)) (not_le.2 (Finset.mem_range.1 hi))
  have hdiam := hN' (g (N + 2)) ((Nat.le_succ N).trans (hge (N + 1))) (g (N + 1)) (hinc N) n (k (N + 1)) hn hunt
    (stay_meets X F hy (hP (N + 1)) (hN (N + 1)) (hst (N + 1))).1
  have hbd : Bornology.IsBounded (closure (childDomain (k (N + 1)))) :=
    ((isBounded_ball : Bornology.IsBounded (ball (0 : ℂ) 1)).subset hD).closure
  have hm : ∀ t : ℝ, |t| < r → z + (t : ℂ) ∈ closure (childDomain (k (N + 1))) := fun t ht =>
    subset_closure (hcon (N + 1) (hb (by rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real]; exact ht)))
  have h3 := dist_le_diam_of_mem hbd (hm (r / 2) (by rw [abs_of_pos (by linarith)]; linarith)) (hm (-(r / 2)) (by rw [abs_neg, abs_of_pos (by linarith)]; linarith))
  rw [dist_eq_norm, show z + ((r / 2 : ℝ) : ℂ) - (z + ((-(r / 2) : ℝ) : ℂ)) = (r : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] at h3
  linarith

end CriticalFK.P1905
