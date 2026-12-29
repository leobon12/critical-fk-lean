import CriticalFK.P1993Plan
import CriticalFK.P2058Order

/-! P2058: PLAN for `P1993.Gap5` (order of the routes). The words are in `P2058Defs`; `P2058Order` proves `Curves`, `Arrivals`, `Jumps` and `Breaks` from them (nothing random, finished). Left are two
facts on ONE exploration (`Gap1`, `Gap2`), what the moved exploration inherits (`Gap3`), and one induction over the addresses (`Gap4`). The pieces do not use each other. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2058
open CriticalFK.I01
open K13 (Data IsExploration)
open P1552 P1553 P1993
open P1622 (Explored ForPairs)
open P598 (Inside)

/-- TWO ROUTES OF ONE CALLER THROUGH ONE POINT. Prove it for one fresh disk (`P1862.OnFresh`), then all callers by `P1862.transfer` with `P1902.Gap3_of` and `P1992.lower` as in `P1991.good1_ae` and
`contacts_every`; there `P2037.agree_iff` turns `Agree` into q < τ. One disk, targets i ≠ k, trunks β_i, β_k, separation time T = τ i k (`P2037.Fan`, `Cut`, `Split`). If β_i s = β_k s', then by
`S10.L6_5` (`MeetsOnlyOnCommonPrefix`) and `S10.P5_7_line` (second clause: the trunk is this level line; see `P2038.fresh_straight`, `Straight.order`, `P222.common_prefix_eq`) β_i on [0,s] and β_k on [0,s']
run through the same points in the same order. They agree before T. So if s ≤ T, then s = s' (simple trunks), and all is proved. Suppose s > T; then s' > T, and the arc β_i(T,s) lies on β_k(T,s').
By `P2037.trunk_after` it is in the closure of what is left for i AND of what is left for k (`Cut.region`); these are disjoint components off the trace up to the cut (`P149.bornRegion_off_target`), so
near a point of the open disk off this trace there is only one of them (cap argument at the end of `Fan.trunk_ne`). So the arc lies on the circle or on this earlier trace, by simplicity of the trunk on
loops traced before (`S44.IsTour.off`, `tours`). But times of the trunk on the real line, and on one loop, are closed sets without inner points (`P472.Crit.t_real`, `thin`; `P472.Smp.trunk_at`,
`th_strict`, `th_cont`; `P1991.Rim.full` gives `Full4`, so `env.smp.crit`), and the loops are countably many: contradiction to Baire. Tested: s = 0, s = T, i = k. -/
def Gap1 : Prop := EveryKind fun r => ∀ A, Tour r A → Once r A

/-- TWO CALLERS WITH A COMMON ARC WHICH LOOK THE SAME ARE ONE. Let n ≠ m be visited. Go to their fresh entrances (`P2037.entrance`, `run_caller`, `below_root`, `Path.two`; `P1862.reg`, `kid_step`,
`Step.sub`, `P2037.below_reg`, `kids_apart`, `P1862.root_two`). Case 1: neither is below the other; their regions are disjoint (disjoint pieces of one address, or the two sides of the central loop).
Case 2: m lies below n (or n below m). Then the region of m lies in ONE piece π which some route (n,g) cuts off at a time t at an address of n, and its child is a FRESH caller: a loop, or a piece on
which no target stays. In both cases use the arc: jump times are dense (`P1991Ready` `ready_ae`, or `P2037.Solid.dense`, `P472.jumps_dense`), and at a jump time v of (n,j) the point of the trunk is in the
closure of the piece at v (`P1553.Finish.pinch`, for every kind `P2005.finish_every`), so this piece meets O. It lies in the region of n, which is the region of m in O (`Look`, first clause: domain;
`P1864.mem_region`). In case 1 this is a contradiction. In case 2 every piece of (n,j) in the arc meets π; but at most two do: before the separation of g and j they are pieces of (n,g) too, so disjoint from
π unless v = t (`Split.disj`); after it pieces of the two routes are disjoint, except that of the separation time; and π itself is not cut off there, since the target j stays on that piece
(`Split.stay`, `of_stay`), so its child would not be fresh. If n lies below m, exchange them: by continuity and injectivity of the trunks (`P2038.level_every`) the arc of (n,j) is an arc of (m,k), of positive
length. `P1862.transfer`, `P2037.splits_draw`, `P1992.lower` give all this for every kind. -/
def Gap2 : Prop := EveryKind fun r => ∀ A, Tour r A → Single r A

/-- WHAT THE MOVED EXPLORATION INHERITS. w is r seen through w ↦ z + a w in the unit t, but only its TREE (`Moved.input`), its fields and its ends are known to be those of r; so all goes address by address. Let B be the
visits of r, with `P1991.Fine r B` and `P1552.Level` (`P1991.sound_ae`, `P2038.level_every`). (1) Links: starts are 0 in both or in none (`Births.source`, `goes_on`), so both are fresh or not; the
goals are equal (`P2056.goal_moved`, `P1991.goal_read`); the cells correspond (`P2056.cell_seen`, `P1996.core_seen`), so do cuts (`P1996.born_seen`, `Births.born`: time - start is multiplied by t) and
the signs of the jumps (`Births.sign`). (2) Callers: regions correspond (cell of the fresh entrance, `P2067.fits_regular`), so numbers do (`P2056.names_of`, or `Over` if z = 0, a = 1, as in
`P1991.partner_of`; compare `P2056.mate`, `base_over`, which use only the signed field and the root: here `Moved.signed`, `Moved.root` with `Alike.signed`, `Alike.root`). `Moved.ends` then moves the targets.
(3) Points: `Births.trunk` of w and of r with the trunk of a moved input (ε is multiplied by t; from the definition of `P598.trunk`, as `P1996.span_seen`) and `Level.cont` (arc shrinks to one point) give
track of w at start + s = moved track of r at start + s t. (4) `Held`: `near` from `Finish.around`, `Births.all`, `Births.core`, `P1855.core_kid`, `Tour`; `inside` from the region of the entrance; `keep` is
`P1991.Contacts.keep` of r with (3) and `Finish.starts`; `least` is `Contacts.stays` of r (the goal is the least target which stays); `arc` is `Contacts.some` of r, where the rim is closure minus region
(injective charts, `Sharp.charts`). -/
def Gap3 : Prop := Twins (fun _ _ _ _ _ _ _ => True) fun _ _ _ w A _ _ => Held w A

/-- PARTNERS. Induction over the address b (`K13.address_cases`), as `P1991.kid_mate` with `Ways` and `Alike` for its hypotheses on pairs, in ONE frame. Numbers: w and w' have one signed field and root, so the
same callers (`P1853.caller_over`, `met_over`, `root_over`) and equal regions (`P1864.fits_of`, `P2056.region_fits`). If the cell of the kid d = kid b i meets P, so does that of b (`P1855.core_kid`,
`Tour`): take b' and θ. The cut (u,σ) of d is a cut (θ u,σ) of b' (`Route`, `Births.all`, `K13.cut_unique`), number i'; d' = kid b' i'. Bits: `Births.sign`. d and d' are fresh together: for a positive jump
always; for a negative one by `Held.arc` and `P1991.Contacts.some` for w' (`contacts_every`), as pieces and rims are the same sets. Fresh: the same region and kind, so by `K13.Names` one caller; goal 0;
its target is the same by `Alike.goals` if the cell leaves V, else by `Alike.all`; θ' from `Ways`, starts 0. Same with the two roots. Not fresh: goal g of d is the least target in the cell
(`Held.least`), and so is that of d' (`Contacts.stays`). If the cell leaves V, targets up to g are the same (`Alike.goals`), so goals are equal; if it lies in V, the ordered lists in V are the same
(`Alike.list`, `P2006.localTarget_iff`, `entry_one`), so the least ones are one point. `Ways` gives θ' for these goals, and θ' u = θ u: by `Held.keep` and `Contacts.keep` both are the time at which the route
of d' passes the point of the cut (`Contacts.simple`). -/
def Gap4 : Prop := Twins (fun _ P _ w A w' A' => Ways P w A w' A' ∧ Held w A) fun _ P _ => Partners P

/-- **The plan for `P1993.Gap5`.** -/
theorem Gap5_plan (g1 : CriticalFK.P2058.Gap1) (g2 : CriticalFK.P2058.Gap2) (g3 : CriticalFK.P2058.Gap3) (g4 : CriticalFK.P2058.Gap4) : CriticalFK.P1993.Gap5 := by
  intro κ κ' Ω Ω' _ _ _ _ x y T T' F F' L N t hx hy e1 e2 e3 ht e4 q q' hq hq' z a ha U V W P Q hVU hWV hPW hPQ hQV hQc
  obtain ⟨S3,T3,s3,t3,h3⟩ := g3 κ κ' Ω Ω' x y T T' F F' L N t hx hy e1 e2 e3 ht e4 q q' hq hq' z a ha U V W P Q hVU hWV hPW hPQ hQV hQc
  obtain ⟨S4,T4,s4,t4,h4⟩ := g4 κ κ' Ω Ω' x y T T' F F' L N t hx hy e1 e2 e3 ht e4 q q' hq hq' z a ha U V W P Q hVU hWV hPW hPQ hQV hQc
  refine ⟨S3 ∩ S4,{r' | (∀ A, Tour r' A → Once r' A) ∧ (∀ A, Tour r' A → Single r' A) ∧ r' ∈ T3 ∧ r' ∈ T4},s3.and s4,
    (g1 κ' Ω' y T' F' N hy q' hq').and ((g2 κ' Ω' y T' F' N hy q' hq').and (t3.and t4)),?_⟩
  rintro r ⟨r3,r4⟩ r' ⟨k1,k2,k3,k4⟩ w hw A A' hG hF hG' hF' hA hW
  have hH := h3 r r3 r' k3 w hw A A' hG hF hG' hF' hA trivial
  have H : Uses U V W P Q w A r' A' := ⟨hG,hG',hF,hA,hW,hH,k1 A' hG'.tour,k2 A' hG'.tour,h4 r r4 r' k4 w hw A A' hG hF hG' hF' hA ⟨hW,hH⟩,
    image_mono (subset_closure.trans hWV.2),image_mono hPW,image_mono (subset_closure.trans hPQ.2)⟩
  exact ⟨⟨H.curves,H.arrivals⟩,H.jumps,H.breaks⟩

end CriticalFK.P2058
#print axioms CriticalFK.P2058.Gap5_plan
