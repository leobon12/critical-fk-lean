import CriticalFK.P2028Defs

/-! P2028: the plan of `P1899.Gap3` (the first m addresses of shell and prototype), four pieces which do not use each other. READ FIRST `P2028Defs` (the words; all is typed there; the assembly
`Gap3_from` with the Borel sets B n is proved there). r is the shell, r' the prototype; lengths and times of r' are those of r divided by t = `ratio i`.
Everything known about ONE exploration is needed for `IsSurface` only, never for blocks or a standard Borel space: take the inner lemmas (over `inputLaw ⊗ₘ q`) and `P1992.lower`, not `ForTwo`, `Everywhere`. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2028

/-- A FIXED POINT IS OFF THE TREE. For a fixed point p of the sphere (also p = ∞), for almost every explored input: in every cell which contains p, p is an inner point of the closed cell of one child.
(a) p is not on the central loop: fixed point in the chart `marks`, loops of the whole plane (`P1826.rings_ae`, `P783Loops.cle_avoids`, `P1064.ae_avoids`). (b) One caller n, one target j: given the chart of n (clause `charts` of
`K13.IsExploration`, `BirthMarginal`: field in the disk is absolutely continuous to a fresh free field GIVEN metadata and chart) the point w = embed⁻¹ p is a fixed point of the disk, so copy the proof of `P1862.transfer` with a property Q which
may also read the chart (a set in chart × ends × field; `P1862.OnFresh` alone does not see the chart), heights are integers by `P1901.mean_int_ae`. (c) For a fixed w in the open disk and fixed good marks the path misses w almost surely:
`P465.Good.where_full` and `P465.trace_mo` (P465Null) put the path into trunk and loops; trunk: `P464.line_chordal`, `P464.ch_off`; loops: `point_off` in P212CaptureAe. (d) w off the path is cut off: `P100.Cuts`, `P1862.Pieces`, `P2042.off_node`, and the cut
is a jump (`P229.component_mem`, `P229.component_jump`). (e) Induction over addresses (`K13.address_cases`): region of a child is a piece of the parent; a later jump is the jump of a child (`P1552.Births.all`, `Births.core`, from
`P2036.marks_every`), pieces before the start of a visit miss its part (`P1991.Contacts`). A piece is open, so it lies in the interior of its closure. -/
def Gap1 : Prop := Points

/-- THE LENGTH OF A PIECE IS READ NEAR ITS BOUNDARY. There is a set 𝒢 of disks with `LocalLengths` which contains, for almost every explored input, all disks which the branches (n,j) cut off. (That such a disk is a `P223.GoodDisk` in its own
chart is NOT claimed: the chart depends on the disk, so the two special points 0, ∞ of the half-plane need not be the marks of the critical disk.) Take for 𝒢 the disks D such that for almost every automorphism θ (`S04.automorphismLaw`) and all k
the reader `P1818.total` in the collar number k of the half-plane gives the total length of D from the field of D moved by θ (constants as in `P1818.disk_total`: `S04.boundaryScale 2`). (a) A critical disk is in 𝒢: its field is `P291.Nice`
(`P223.goodSet_ae` or `P291.nice_ae`), and `P1818.total_chart` holds for EVERY automorphism ψ and every window with flat edge. (b) `LocalLengths`: `total V` reads V only; the null sets of θ are kept by composition (`S04.HaarClass`, `P88`),
so one θ serves both disks; shift by τ: `P1818.cut_value` (last lines), `P291.cr_shift`. (c) 𝒢 is Borel (`P1818.measurable_total`, `P1818Read`) and does not change under automorphisms: the test `0 on 𝒢, 1 off 𝒢` is `S05.RootInvariant 2`
(pattern: `P231.rootTest`, `rootTest_invariant`, `measurable_rootTest`; `P430.ok_iff`), so `P231.ae_child_test` gives it for all disks which a critical branch cuts off, exactly as in `P229Root` for `Intr`. (d) From one branch law to all callers
as in `P1853.nodes_good` or `P1862.transfer`; the unit of length: `P1897.upD`, `P2055.disk_resc`. `S05.pulledDisk 2 D ch.chart` is the disk of the raw cut: `P2042.off_node`, `P100.raw_iff`. -/
def Gap2 : Prop := Pieces

/-- ONE CALLER IN BOTH. r, r' in one full set, alike off the balls, the caller n' of r' is the caller n of r and its rim misses the balls. (a) `Shared`: rim off the balls in r' too (frontier is moved by the homeomorphism `P1991.move`), so
`ExploredAlike.far` gives the ends and `P1992.rim_moved` (U = complement of the balls, `P1992.real_moved`; the pole has no length, `P2027.lng_null`, `P2027.both_off`) automorphism and lengths. (b) `P1991.twin_callers` with `P1991.able_ae`,
`P1991.sweeps_ae`, `P1991.matched_base` (they need `IsSurface` only) gives `Follows` with a change of time Θ. (c) A jump of r before T whose piece has its rim off the balls: the piece of r' is its image, and |jump| of r' is |jump| of r divided
by t. New, but short: the charts of the piece and of its
image differ by an automorphism θ of the disk (`P229.region_aut` without its use of U; `P231.exists_relative`), the ball and the pole lie in a compact part of the piece, so in a collar both fields are read (`P229.region_read`, `Pulls`) where the real
fields differ by the similarity and - log t: apply `LocalLengths` with τ = - log t; then `P229.component_jump` (perimeter = |jump|), `P2042.off_node`; the signs are those of `Follows.jump`. (d) Start: sides at time 0 are arcs between source and goal (`P1860.NiceFan.left`, `right`), so
they have the factor 1/t. (e) Then `P1992.clock_shift` (from s = 0, F = ∅) gives Θ u = u/t for u ≤ T, and `P1992.side_shift` the sides. Their `Route` for K13 branches: `P1860.NiceRun`, `P1991.Ready`, `P2055.lines_ae`, `P229.PathRecovery`,
as in the users of P1992Clock. `PiecesIn 𝒢` for r and r' is GIVEN (𝒢 is any set with `LocalLengths`). -/
def Gap3 : Prop := Branches

/-- INDUCTION OVER THE ADDRESSES. Deterministic, r and r' in one full set of samples with `Fine` (`P1991Mate`; `Contacts` and `Finish` for `IsSurface` as inside `contacts_every`, `P2005.finish_every`), `TwinRoots` (`P1991.twin_roots`), regular
pieces (`P2042.Firm`). GIVEN is `Callers`. Claim for the visits V, V' of an address a with number < m: same region, goal, bits, V'.start = V.start/t, V'.part seen from the shell = V.part, touching point moved, `Shared`; and every ball misses the
closed region of the CALLER of a or lies inside one piece of its branch (n,g). For a fresh a the last part is `Held`. If a keeps its caller, the branch to the new goal is that of the parent up to the jump (`Contacts.keep`, `P1552.Agree`), a ball in
an older piece stays there, a ball in a later piece of the parent misses the path up to the jump, hence the frontier of the piece cut off at the jump; a ball in the part of a is in a child of a by `Held`. Shortest invariant: every ball misses the whole path of the branch (rim, trunk and loops); the frontier of a piece lies in rim and path. So all balls miss the frontiers of all
pieces (different pieces are disjoint and open): `Clear` for every T < life, `RunAlike` for all T, and lives have the factor 1/t (`Finish.finite`, `arrives`, `avoids`). Then: u ↦ u/t carries `Cut`, `Stays`, `spot`, `label`, `Child`, `Names`
over: copy `P2055Visit` (`cut_shr`, `stays_shr`, `label_shr`, `shows_shr`: same factor) and `P1853.Twin.child`, `number`; turns: `P1992.turn_moved`; `MovedCaller` for two callers with corresponding regions: `P1991.node_moved`, `P1991.domain_moved`, `P2056Mate`; after the life all sides are 0 (`P470.len_dead`). Node without area: `convertNode`. ALL children j
(also with large numbers): cell = closure of a piece; rim off the balls, so `Shared`; label, source and sides at time 0 need `RunAlike` only up to the start (T = 0 for fresh children; T = start otherwise, and up to there `Clear` holds).
Numbers: `P1991.encode_kid`. The central loop is the frontier of the root region, so `ExploredAlike.spot` applies. -/
def Gap4 : Prop := Induction

/-- **`P1899.Gap3`** from the four pieces. -/
theorem Gap3_plan (h1 : CriticalFK.P2028.Gap1) (h2 : CriticalFK.P2028.Gap2) (h3 : CriticalFK.P2028.Gap3) (h4 : CriticalFK.P2028.Gap4) : CriticalFK.P1899.Gap3 :=
  Gap3_from h1 h2 h3 h4

end CriticalFK.P2028
#print axioms CriticalFK.P2028.Gap3_plan
