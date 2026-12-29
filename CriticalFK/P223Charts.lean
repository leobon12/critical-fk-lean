import CriticalFK.P223Pattern

/-! Rational windows, and the passage from a pattern on a window to the
pattern of the same caller on a smaller window. -/
noncomputable section
open MeasureTheory Set Filter Topology
open IGBlueprint hiding Wall
open scoped ENNReal Classical
namespace CriticalFK.P223
open S10 S11

/-- The open rational ball with code b. -/
def rball (b : BallIx) : Window := win (Metric.ball (MoT.S05M2.rpt b.1) (b.2 : ℝ))

theorem points_rball (b : BallIx) :
    points (rball b) = Metric.ball (MoT.S05M2.rpt b.1) (b.2 : ℝ) := Metric.isOpen_ball.interior_eq

theorem closure_rball (b : BallIx) : closure (points (rball b)) ⊆ bset b := by
  rw [points_rball]; exact Metric.closure_ball_subset_closedBall

/-- The union of finitely many rational balls. -/
def rwin (l : List BallIx) : Window := win (⋃ b ∈ l, points (rball b))

theorem points_rwin (l : List BallIx) : points (rwin l) = ⋃ b ∈ l, points (rball b) :=
  (isOpen_biUnion fun b _ => (rball b).isOpen).interior_eq

theorem closure_rwin (l : List BallIx) : closure (points (rwin l)) ⊆ ⋃ b ∈ l, bset b := by
  refine closure_minimal ?_ ?_
  · rw [points_rwin]
    exact iUnion₂_mono fun b _ => subset_closure.trans (closure_rball b)
  · have hf : {b | b ∈ l}.Finite := l.finite_toSet
    exact hf.isClosed_biUnion fun b _ => Metric.isClosed_closedBall

/-- A compact set with an open cover has a finite rational cover, each member
well inside a member of the given one. -/
theorem exists_rational_cover {ι : Type} {K : Set ℂ} (hK : IsCompact K) (O : ι → Set ℂ)
    (hO : ∀ i, IsOpen (O i)) (hc : K ⊆ ⋃ i, O i) :
    ∃ l : List BallIx, K ⊆ ⋃ b ∈ l, points (rball b) ∧ ∀ b ∈ l, ∃ i, bset b ⊆ O i := by
  have h (x : ℂ) (hx : x ∈ K) : ∃ b : BallIx, x ∈ points (rball b) ∧ ∃ i, bset b ⊆ O i := by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hc hx)
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (hO i) x hi
    obtain ⟨r, hr0, hr⟩ := exists_rat_btwn (show (0 : ℝ) < ε / 2 by positivity)
    obtain ⟨q, hq⟩ := dense_rpt'.exists_dist_lt x (show (0 : ℝ) < r from hr0)
    refine ⟨(q, r), by rw [points_rball]; exact hq, i, fun y hy => hb ?_⟩
    have h1 : dist y (MoT.S05M2.rpt q) ≤ r := Metric.mem_closedBall.1 hy
    rw [Metric.mem_ball]
    calc dist y x ≤ dist y (MoT.S05M2.rpt q) + dist (MoT.S05M2.rpt q) x := dist_triangle _ _ _
      _ < ε := by rw [dist_comm (MoT.S05M2.rpt q) x]; linarith
  choose! b hb hbi using h
  obtain ⟨t, htK, ht⟩ := hK.elim_nhds_subcover (fun x => points (rball (b x)))
    fun x hx => (rball (b x)).isOpen.mem_nhds (hb x hx)
  refine ⟨t.toList.map b, fun x hx => ?_, fun c hc => ?_⟩
  · obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht hx)
    exact mem_iUnion₂.2 ⟨b y, List.mem_map_of_mem (Finset.mem_toList.2 hy), hxy⟩
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hc
    exact hbi y (htK y (Finset.mem_toList.1 hy))

/-- The pattern on a smaller window V, without depth labels. -/
def shrink (V : Window) (P : CellPattern) : CellPattern where
  domain := P.domain ⊓ V
  rim := ⟨⟨closure (P.rim.trace ∩ points V), isClosed_closure⟩, fun _ => 0⟩
  layers k := ⟨⟨closure ((P.layers k).trace ∩ points V), isClosed_closure⟩,
    fun n => if rationalPoint n ∈ points V then (P.layers k).label n else 0⟩
  grouping k i j := decide (rationalPoint i ∈ points V ∧ rationalPoint j ∈ points V) &&
    P.grouping k i j
  side := P.side
  kind := P.kind
  relativeDepth := []

theorem closure_shrink {A V W : Set ℂ} (hV : IsOpen V) (hVW : V ⊆ W) :
    closure (closure (A ∩ W) ∩ V) = closure (A ∩ V) := by
  apply subset_antisymm
  · refine closure_minimal ?_ isClosed_closure
    refine (hV.closure_inter).trans (closure_mono ?_)
    exact fun x hx => ⟨hx.1.1, hx.2⟩
  · exact closure_mono fun x hx => ⟨subset_closure ⟨hx.1, hVW hx.2⟩, hx.2⟩

theorem shrink_restrict (C : UnroutedCaller) {V W : Window} (hVW : points V ⊆ points W)
    (o : DepthOrigins) : shrink V (restrictCaller C W o) = restrictCaller C V [] := by
  have hdom : (restrictCaller C W o).domain ⊓ V = (restrictCaller C V []).domain := by
    apply TopologicalSpace.Opens.ext
    change interior (points C.node.domain ∩ points W) ∩ points V =
      interior (points C.node.domain ∩ points V)
    have h1 : interior (points C.node.domain ∩ points W) = points C.node.domain ∩ points W :=
      (C.node.domain.isOpen.inter W.isOpen).interior_eq
    have h2 : interior (points C.node.domain ∩ points V) = points C.node.domain ∩ points V :=
      (C.node.domain.isOpen.inter V.isOpen).interior_eq
    rw [h1, h2, inter_assoc, inter_eq_self_of_subset_right hVW]
  have hrim : (shrink V (restrictCaller C W o)).rim = (restrictCaller C V []).rim := by
    refine congrArg (fun A => Layer.mk A _) (TopologicalSpace.Closeds.ext ?_)
    exact closure_shrink V.isOpen hVW
  have hlay : (shrink V (restrictCaller C W o)).layers = (restrictCaller C V []).layers := by
    funext k
    refine congrArg₂ Layer.mk (TopologicalSpace.Closeds.ext (closure_shrink V.isOpen hVW)) ?_
    funext n
    change (if rationalPoint n ∈ points V then
      (if rationalPoint n ∈ (points W ∩ points C.node.domain) \ stageTrace C k then
        stageMean C k (rationalPoint n) else 0) else 0) =
      if rationalPoint n ∈ (points V ∩ points C.node.domain) \ stageTrace C k then
        stageMean C k (rationalPoint n) else 0
    by_cases hn : rationalPoint n ∈ points V
    · simp [hn, hVW hn]
    · simp [hn]
  have hgr : (shrink V (restrictCaller C W o)).grouping = (restrictCaller C V []).grouping := by
    funext k i j
    refine Bool.eq_iff_iff.2 ?_
    change (decide _ && decide _) = true ↔ decide _ = true
    simp only [Bool.and_eq_true, decide_eq_true_eq, Set.mem_sdiff]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨_, h3⟩, ⟨_, h4⟩, h5⟩; exact ⟨⟨h1, h3⟩, ⟨h2, h4⟩, h5⟩
    · rintro ⟨⟨h1, h3⟩, ⟨h2, h4⟩, h5⟩; exact ⟨⟨h1, h2⟩, ⟨hVW h1, h3⟩, ⟨hVW h2, h4⟩, h5⟩
  change CellPattern.mk ((restrictCaller C W o).domain ⊓ V) (shrink V (restrictCaller C W o)).rim
    (shrink V (restrictCaller C W o)).layers (shrink V (restrictCaller C W o)).grouping
    C.interiorSide C.kind [] = _
  rw [hdom, hrim, hlay, hgr]; rfl

theorem finite_lists {A : Type} {S : Set A} (hS : S.Finite) (n : ℕ) :
    {l : List A | l.length = n ∧ ∀ x ∈ l, x ∈ S}.Finite := by
  let _ := hS.fintype
  refine ((List.finite_length_eq S n).image (List.map Subtype.val)).subset ?_
  rintro l ⟨hl, hx⟩
  exact ⟨l.attach.map fun x => ⟨x.1, hx x.1 x.2⟩, by simpa using hl, by simp⟩

end CriticalFK.P223
