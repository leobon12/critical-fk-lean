import CriticalFK.P1993Defs
import CriticalFK.P1998Plan
import CriticalFK.P1868Use

/-! P1993: PLAN for `P1998.Gap7` (remaining cells inside W, with similarity and balls), and so for `P1622.Gap4`. The words are in `P1993Defs`; `Tour`, `track`, `side`, `jump`, `piece`, `life`,
`Covers`, `Look`, `Mates`, `Curves`, `Jumps`, `Breaks`, `Readouts`, `Children` in `P1552Defs`; `Good` in `P1552Pass`; `Finish`, `Arrivals`, `Rims`, `Roots`, `Together` in `P1553Defs`.
Route: r, an explored input of x, is moved into the frame and the unit of y (Gap2); then it is alike with r' near W (Gap3); then `P1553.all_ends` compares the ends. The pieces do not use each
other. Gaps 4 to 8 speak of w and r' in ONE frame: no similarity, ball or unit is left in them, and callers have the same numbers in both. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1993
open CriticalFK.I01
open K13 (Data IsExploration)
open P1552 P1553
open P1622 (Explored ForPairs inUnit FromShared)
open P1998 (reframe MovedFields MovedEnds FromMoved)
open P598 (Inside)

/-- GOOD EXPLORATIONS OF EVERY KIND. Births, coverings, level and finish hold for almost every exploration of every surface, also of exact size. Their proofs should read only `K13.IsExploration` and the class of the marked sphere (`P1860.nice_ae`, `P1862.transfer`,
`P1864`, `P1853.nodes_good` are stated for a law with `IsExploration`), not the kind. -/
def Gap1 : Prop := EveryKind fun r => ∀ A, Tour r A → Good r A ∧ Finish r A

/-- CHANGE OF FRAME AND UNIT. Almost every exploration r, seen through w ↦ z + a w in the unit t, is a good exploration w again (`Moved`). Construction: signed field `(zoomFields z a 0 _).2`; real field
moved and lowered by log t; central wall and callers take the numbers which the moved signed field gives them (match regions by `K13.Names`; the canonical callers of the moved field are the moved
callers, as only domain, kind and mean matter: `P1896.slot_unique`); charts composed with the inverse of `affineSphere z a`; the disk is `S04.diskState 2` of the strip field lowered by
log t; ends the same points of the disk. Then lengths are divided by t, areas by t² (`S04.diskState`, critical measures under a constant shift), all branches have the same geometry and, since the
clock counts small jumps, life and times are divided by t (`P230Clock.Rescaled`, `P1624.route_convert`; `K13.Rescales` states the case z = 0, a = 1). Visits: the same with start / t. The tree is
`convertTree t` of the old one; `core` and `placed` follow because `gaugeMap .marks` of `reframe z a v` is the old one followed by the inverse similarity (distinct marks, a ≠ 0). `Good`
and `Finish` move clause by clause. `Sharp` of r: `P1853.nodes_good`, `reads_good`, `charts_good`. Extreme cases tested by hand: t = 1, z = 0, a = 1 (w = r up to `diskState`), a not real. -/
def Gap2 : Prop := ∀ (t : ℝ) (z a : ℂ), 0 < t → a ≠ 0 →
  EveryKind fun r => ∀ A, Tour r A → Good r A → Finish r A → ∃ w B, Moved t z a r w ∧ Good w B ∧ Finish w B

/-- THE NUMBER n. For almost every r there is an n such that `MovedEnds n` gives `Alike`. (i) Finitely many addresses have a cell which meets the closure of W and leaves V: such a cell has diameter at
least the distance of W from the complement of V, and for each δ only finitely many cells are larger than δ (mesh of the tree: `S12.UniformCellMeshExact`, `S12.L7_2`; `P1761Found`). n is larger than
the caller and the goal of each of them. (ii) Then `Alike`: a visited caller with region in V is inside O (`MovedEnds.inner`: `source`, `all`); any other one near W has a fresh cell which crosses, so its
number is below n (`first`: `source`, `goals`); it meets V with its rim or a half layer, or has no target in V at all (`crossing`: `list`). `signed`, `spot`: immediate; `real`: the change of field is
the constant - log t on U and the balls miss U; `root`: one wall has one number (`P1896.slot_unique`). (iii) B n must be BOREL, and `K13.Met` and the visits are not known to be measurable. Read caller
and goal from the tree: the goal at a is the least i with label < 1; the caller of a fresh address is the only k for which the relative lengths from the source to all targets of k are
(label i - source) at a (independent sources: different k almost surely differ), continuing addresses keep the caller of the last address with source ≠ 0. These are Borel in r
(`S11.sourcePoint`, `S04.lengthTurn`, `v.1`, bits `v.2.2`); take a Borel full set on which they are the true ones (`K13.borel_inside`). -/
def Gap3 : Prop := ForPairs fun x y _ _ t => ∀ q q', IsExploration q (inputLaw x) → IsExploration q' (inputLaw y) →
  ∀ (z a : ℂ) (S : Finset ℂ), a ≠ 0 → ∀ U O V W : Window, Inside O U → Inside V O → Inside W V →
  ∃ (B : ℕ → Set Explored) (G : Set Explored), (∀ n, MeasurableSet (B n)) ∧ (∀ᵐ r ∂K13.jointInput x q, ∃ n, r ∈ B n) ∧ (∀ᵐ r ∂K13.jointInput y q', r ∈ G) ∧
    ∀ ρ, 0 < ρ → (∀ s ∈ S, Disjoint (Metric.closedBall s ρ) (U : Set ℂ)) → ∀ n, ∀ r ∈ B n, ∀ r' ∈ G,
      MovedFields t z a U S ρ (P1622.fieldsAt r,P1622.fieldsAt r') → MovedEnds z a V O n r.2 r'.2 →
        ∀ w, Moved t z a r w → ∀ A A', Good w A → Finish w A → Good r' A' → Finish r' A' → Alike U V W w A r'

/-- WAYS. A caller n of both trees near P has the same source in both (`Alike.source`), and one region (one signed field, one number). So for one target its branches in w and r' are explorations of
one scalar field in two charts which differ by a Moebius map: same trunk, cut disks and signs, in the same order; only the real fields differ outside of U, hence the clocks. Take
`P231.GoodNode` of both (`Sharp`; for r' `P1853.nodes_good`), the map of the charts as in `P1853.branch_same` (`P1864.exists_change` WITHOUT its clause on the real field, `P231.exists_relative`,
`P1864.mark_change`), and `Similar` from `P231.Match.similar`, whose proof uses the real field only for the last clause of `P100.Cov`; so one has to go through the capacity time of the two
geometries. θ is the map from one quantum clock to the other: both are increasing, continuous and onto the life (`P231.Sound`, `S07.MatchedJumps`), lives are finite (`Finish.finite`); after the end
let θ be a shift. -/
def Gap4 : Prop := Twins (fun _ _ _ _ _ _ _ => True) fun _ P _ => Ways P

/-- ORDER OF THE ROUTES. `Curves`, `Arrivals`, `Jumps`, `Breaks` from `Ways` and `Alike`; no analysis. (i) A caller near P which one tree visits is visited by the other: go down from the root;
each ancestor is near P too, so `Ways` applies to it (whether a target stays on a piece is the same in both, as targets are dense on rims). (ii) Mates are routes of one caller: if two callers look
the same in Q, neither lies in a cell cut off by the other, since the trunk through the common point meets both. (iii) `Curves`: the route which reaches z agrees up to z with the goal of the address
which covers it; this goal is a shared target (`Alike.goals`) or lies in V (`list`). `Arrivals`: the target lies in P, take the one with the same local number. (iv) `Jumps`: two routes of one
caller through one point agree up to this point (`Agree`; a simple trunk does not come back after a separation), then `Ways`. (v) `Breaks`: the goal of an address is the least target which is
left; if the cell before the jump leaves V, the targets up to the goal are the same, and none of them below the goal is left; if it lies in V, the order in V decides. So the goals are the same
point, and the address breaks in both or in none. The bits are those of the caller for its first address, else (false,false). Files: P1552Defs, P1552Route, P1553Follow, P1832Tour. -/
def Gap5 : Prop := Twins (fun _ P _ => Ways P) fun W P Q w A w' A' =>
  (Curves P Q w A w' A' ∧ Arrivals P Q w A w' A') ∧ Jumps W P Q w A w' A' ∧ Breaks P Q w A w' A'

/-- READOUTS. An arc inside P takes the same time in w and r', and a side on which no piece leaves W changes by the same length. As `P1552.Gap7`, for one pair instead of classes of copies: both real
fields are one field on U (`Alike.real`; the unit t is already in w). Small pieces along the arc lie in W and are the same sets by `Jumps`; the length of the rim of a piece is read from the real field near it
(S04.L4_5, `U4_3_intrinsic_version`; `P1863.same_size` for two charts of one disk); the clock is the limit of ε times the number of jumps above ε (S14.PositiveJumpClock, `P1772.up_clock`), the
change of a side is the limit of compensated sums of its jumps (`P1772.big_sum`). -/
def Gap6 : Prop := Twins Jumps Readouts

/-- CHILDREN. A child which two mates lose where they meet, and which stays in W, has the same entry mode, tree and cells in both (`P598.SameChild`). As `P1552.Gap8`, for one pair. By `Jumps` the
two pieces are one set in W, so in V. A fresh child: its caller and all callers below lie in V, with the same sources and targets (`Alike.all`) and touching points; lengths and areas are read from one real
field on U; so the visits below agree by induction over addresses as in `P1853.tour_twin` (with `Twin` only for the callers inside; `P1853.branch_same` with fields which agree near the disk).
A child which is not fresh keeps caller and list: the targets on the piece lie in V and have one order (`Alike.list`), its goal is the least of them, and `normalMode`, `normalTree` number them
again inside the entry; children are ranked by size, and the sizes are the same. Files: P1853Tour, P1853Pair, P1832Tour, P1863Size, P1855 (`inside_same`), I01DefsActualSurface. -/
def Gap7 : Prop := Twins (fun W P Q w A w' A' => Jumps W P Q w A w' A' ∧ Breaks P Q w A w' A') Children

/-- RIMS AND ROOTS. As `P1553.Gap3` and `P1553.Gap4`, for one pair. `Rims`: if two branches are the same from the times u, γ on, up to one target, with all that is left in P, the targets which are still on
the rim are the same, in the same order and at the same distance from the goal: they are those which lie on the remnant (`Finish.below`), `Alike.list` gives the order, and the arc between target and
goal lies on the remnant, so its length is read from one real field (`P1863.same_size`, S04.L4_5). `Roots`: if the cell of a root lies in P, its caller lies in V, source and root point are the
same (`Alike.all`, `spot`); an address of r' which begins with the same cell is the same root (other cells are strictly smaller: `P1855Geo.nest_of`), and the relative length from the root point to the
source is the same in both charts. -/
def Gap8 : Prop := Twins Jumps fun _ P Q w A w' A' => Rims P Q w A w' A' ∧ Roots P Q w A w' A'

/-- A sample has a tour which its tree shows (`P1552.tour_ae` for every kind). -/
theorem tour_every (hF : FieldInputMeasurable) : EveryKind fun r => ∃ A, Tour r A := by
  intro κ Ω _ _ x T F L hx q hq
  have iq := hq.markov
  have hin := hF κ Ω x hx.1 .marks (by decide)
  have i0 := hin.1
  have ip : IsProbabilityMeasure (fieldInputLaw .marks x) := (Measure.isProbabilityMeasure_map_iff hin.2.2.1).2 i0
  have e := P599.map_compProd_pull (fieldInputLaw .marks x) (q.comap Prod.fst measurable_fst) q measurable_fst.aemeasurable
    (ae_of_all _ fun u => rfl)
  have h : ∀ᵐ r ∂(inputLaw x ⊗ₘ q), K13.Realizes r.1 r.2 := hq.shown
  have e1 : (fieldInputLaw .marks x).map Prod.fst = inputLaw x := by
    have hs := (P589.SurfaceInputMeasurable_of κ Ω x hx.1).2
    unfold fieldInputLaw inputLaw
    rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hin.2.2.1]
    conv_rhs => rw [← hin.2.1]
    rw [AEMeasurable.map_map_of_aemeasurable (by rw [hin.2.1]; exact hs) measurable_fst.aemeasurable]
    rfl
  rw [← e1, ← e] at h
  exact (ae_of_ae_map (f := fun s : Full => (s.1.1,s.2)) (p := fun r => K13.Realizes r.1 r.2) (by fun_prop) h).mono fun w hw => hw.tour

theorem moved_mono {R R' : ℝ → Window → SurfaceInput → SurfaceInput → Prop} (h : FromMoved R) (hR : ∀ t W v v', R t W v v' → R' t W v v') : FromMoved R' := by
  intro κ κ' Ω Ω' _ _ _ _ x y T T' F F' L N t hx hy ex ey hv ht hr q q' hq hq' z a S ha U O V W hO hV hW
  obtain ⟨B,G,b1,b2,b3,b4⟩ := h κ κ' Ω Ω' x y T T' F F' L N t hx hy ex ey hv ht hr q q' hq hq' z a S ha U O V W hO hV hW
  exact ⟨B,G,b1,b2,b3,fun ρ hρ hS n r hn r' hG hf he => hR _ _ _ _ (b4 ρ hρ hS n r hn r' hG hf he)⟩

/-- Everything which the deterministic comparisons `P1552.all_passages` and `P1553.all_ends` ask for, at once. -/
theorem compare (hF : CriticalFK.I01.FieldInputMeasurable) (g1 : CriticalFK.P1993.Gap1) (g2 : CriticalFK.P1993.Gap2) (g3 : CriticalFK.P1993.Gap3)
    (g4 : CriticalFK.P1993.Gap4) (g5 : CriticalFK.P1993.Gap5) (g6 : CriticalFK.P1993.Gap6) (g7 : CriticalFK.P1993.Gap7) (g8 : CriticalFK.P1993.Gap8) :
    FromMoved fun t W v v' => (inUnit t v,v') ∈ P598.Passages .marks (points W) ∧ (inUnit t v,v') ∈ P598.Ends .marks (points W) := by
  intro κ κ' Ω Ω' _ _ _ _ x y T T' F F' L N t hx hy ex ey hv ht hr q q' hq hq' z a S ha U O V W hO hV hW
  obtain ⟨B,G,b1,b2,b3,b4⟩ := g3 κ κ' Ω Ω' x y T T' F F' L N t hx hy ex ey hv ht hr q q' hq hq' z a S ha U O V W hO hV hW
  have hVU : Inside V U := ⟨hV.1,hV.2.trans (subset_closure.trans hO.2)⟩
  obtain ⟨M,P,Q,hWP,hPQ,hQV,hQc,hd⟩ := H24.split hW
  have hPW : ∀ i, points (P i) ⊆ points W := fun i => by
    change (P i : Set ℂ) ⊆ (W : Set ℂ)
    rw [hWP]; exact subset_iUnion (fun i => (P i : Set ℂ)) i
  choose S4 T4 s4 t4 h4 using fun i => g4 κ κ' Ω Ω' x y T T' F F' L N t hx hy ex ey hv ht hr q q' hq hq' z a ha U V W (P i) (Q i) hVU hW (hPW i) (hPQ i) (hQV i) (hQc i)
  choose S5 T5 s5 t5 h5 using fun i => g5 κ κ' Ω Ω' x y T T' F F' L N t hx hy ex ey hv ht hr q q' hq hq' z a ha U V W (P i) (Q i) hVU hW (hPW i) (hPQ i) (hQV i) (hQc i)
  choose S6 T6 s6 t6 h6 using fun i => g6 κ κ' Ω Ω' x y T T' F F' L N t hx hy ex ey hv ht hr q q' hq hq' z a ha U V W (P i) (Q i) hVU hW (hPW i) (hPQ i) (hQV i) (hQc i)
  choose S7 T7 s7 t7 h7 using fun i => g7 κ κ' Ω Ω' x y T T' F F' L N t hx hy ex ey hv ht hr q q' hq hq' z a ha U V W (P i) (Q i) hVU hW (hPW i) (hPQ i) (hQV i) (hQc i)
  choose S8 T8 s8 t8 h8 using fun i => g8 κ κ' Ω Ω' x y T T' F F' L N t hx hy ex ey hv ht hr q q' hq hq' z a ha U V W (P i) (Q i) hVU hW (hPW i) (hPQ i) (hQV i) (hQc i)
  -- what holds for almost every exploration of x
  have hX : ∀ᵐ r ∂K13.jointInput x q, (∃ w A, Moved t z a r w ∧ Good w A ∧ Finish w A) ∧
      ∀ i, r ∈ S4 i ∧ r ∈ S5 i ∧ r ∈ S6 i ∧ r ∈ S7 i ∧ r ∈ S8 i := by
    filter_upwards [tour_every hF κ Ω x T F L hx q hq,g1 κ Ω x T F L hx q hq,g2 t z a ht ha κ Ω x T F L hx q hq,ae_all_iff.2 s4,ae_all_iff.2 s5,ae_all_iff.2 s6,
      ae_all_iff.2 s7,ae_all_iff.2 s8] with r ⟨A,hA⟩ a1 a2 k4 k5 k6 k7 k8
    exact ⟨a2 A hA (a1 A hA).1 (a1 A hA).2,fun i => ⟨k4 i,k5 i,k6 i,k7 i,k8 i⟩⟩
  obtain ⟨K,mK,hK,aK⟩ := K13.borel_inside (μ := fun _ : ℕ => K13.jointInput x q) fun _ => hX
  refine ⟨fun n => B n ∩ K,{r' | r' ∈ G ∧ (∃ A, Good r' A ∧ Finish r' A) ∧ ∀ i, r' ∈ T4 i ∧ r' ∈ T5 i ∧ r' ∈ T6 i ∧ r' ∈ T7 i ∧ r' ∈ T8 i},
    fun n => (b1 n).inter mK,?_,?_,?_⟩
  · filter_upwards [b2,aK 0] with r ⟨n,hn⟩ hk using ⟨n,hn,hk⟩
  · filter_upwards [b3,tour_every hF κ' Ω' y T' F' N hy q' hq',g1 κ' Ω' y T' F' N hy q' hq',ae_all_iff.2 t4,ae_all_iff.2 t5,ae_all_iff.2 t6,ae_all_iff.2 t7,ae_all_iff.2 t8]
      with r k ⟨A,hA⟩ a1 k4 k5 k6 k7 k8
    exact ⟨k,⟨A,a1 A hA⟩,fun i => ⟨k4 i,k5 i,k6 i,k7 i,k8 i⟩⟩
  · rintro ρ hρ hS n r ⟨hr1,hr2⟩ r' ⟨hG,⟨A',hg',hf'⟩,hT⟩ hf he
    obtain ⟨⟨w,A,hw,hg,hfi⟩,hs⟩ := hK r hr2
    have hal := b4 ρ hρ hS n r hr1 r' hG hf he w hw A A' hg hfi hg' hf'
    have hm : ∀ i, Pair W (P i) (Q i) w A r' A' := fun i => by
      obtain ⟨u4,u5,u6,u7,u8⟩ := hs i
      obtain ⟨v4,v5,v6,v7,v8⟩ := hT i
      have w4 := h4 i r u4 r' v4 w hw A A' hg hfi hg' hf' hal trivial
      obtain ⟨⟨c1,c2⟩,c3,c4⟩ := h5 i r u5 r' v5 w hw A A' hg hfi hg' hf' hal w4
      have w6 := h6 i r u6 r' v6 w hw A A' hg hfi hg' hf' hal c3
      have w7 := h7 i r u7 r' v7 w hw A A' hg hfi hg' hf' hal ⟨c3,c4⟩
      obtain ⟨c5,c6⟩ := h8 i r u8 r' v8 w hw A A' hg hfi hg' hf' hal c3
      exact ⟨⟨c1,c3,c4,w6,w7⟩,c2,c5,c6⟩
    have k1 : (w.1.1,r'.1.1) ∈ P598.Passages .marks (points W) := all_passages hWP hPQ hd hg hg' fun i => (hm i).base
    have k2 : (w.1.1,r'.1.1) ∈ P598.Ends .marks (points W) := all_ends hWP hPQ hd hg hg' hfi hf' hm
    rw [hw.input] at k1 k2
    exact ⟨k1,k2⟩

/-- **The plan for `P1998.Gap7`.** -/
theorem Gap7_plan (hF : CriticalFK.I01.FieldInputMeasurable) (g1 : CriticalFK.P1993.Gap1) (g2 : CriticalFK.P1993.Gap2) (g3 : CriticalFK.P1993.Gap3)
    (g4 : CriticalFK.P1993.Gap4) (g5 : CriticalFK.P1993.Gap5) (g6 : CriticalFK.P1993.Gap6) (g7 : CriticalFK.P1993.Gap7) (g8 : CriticalFK.P1993.Gap8) :
    CriticalFK.P1998.Gap7 := moved_mono (compare hF g1 g2 g3 g4 g5 g6 g7 g8) fun _ _ _ _ h => h.2

/-- **The passages of `P1998.Gap6`** from the same pieces: for that text only the rings are left. -/
theorem passages_plan (hF : CriticalFK.I01.FieldInputMeasurable) (g1 : CriticalFK.P1993.Gap1) (g2 : CriticalFK.P1993.Gap2) (g3 : CriticalFK.P1993.Gap3)
    (g4 : CriticalFK.P1993.Gap4) (g5 : CriticalFK.P1993.Gap5) (g6 : CriticalFK.P1993.Gap6) (g7 : CriticalFK.P1993.Gap7) (g8 : CriticalFK.P1993.Gap8) :
    FromMoved fun t W v v' => (inUnit t v,v') ∈ P598.Passages .marks (points W) := moved_mono (compare hF g1 g2 g3 g4 g5 g6 g7 g8) fun _ _ _ _ h => h.1

/-- The special case z = 0, a = 1 without balls: the old text. -/
theorem old_Gap4_plan (hF : CriticalFK.I01.FieldInputMeasurable) (g1 : CriticalFK.P1993.Gap1) (g2 : CriticalFK.P1993.Gap2) (g3 : CriticalFK.P1993.Gap3)
    (g4 : CriticalFK.P1993.Gap4) (g5 : CriticalFK.P1993.Gap5) (g6 : CriticalFK.P1993.Gap6) (g7 : CriticalFK.P1993.Gap7) (g8 : CriticalFK.P1993.Gap8) :
    CriticalFK.P1622.Gap4 := P1998.from_one (Gap7_plan hF g1 g2 g3 g4 g5 g6 g7 g8)

end CriticalFK.P1993
#print axioms CriticalFK.P1993.Gap7_plan
#print axioms CriticalFK.P1993.passages_plan
#print axioms CriticalFK.P1993.old_Gap4_plan
