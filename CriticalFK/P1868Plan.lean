import CriticalFK.P1868Main
import CriticalFK.P1868Pools
import CriticalFK.P1868Sample
import CriticalFK.P1868Use
import CriticalFK.P1759Levels
import CriticalFK.P557Plan
import CriticalFK.P599Plan
import CriticalFK.P701Plan
import CriticalFK.P1817Pools
import CriticalFK.P1468
import CriticalFK.P1469
import CriticalFK.P1470
import CriticalFK.P1471
import CriticalFK.P1472Close
import CriticalFK.P1473
import CriticalFK.K14Pieces
import CriticalFK.P1620

/-! PLAN for `P557.Gap4` (`P557.ShellCatalogue`): the plans P1602 and P1759 over `K13.IsExploration` (nothing satisfies the old `P598.IsRealization`).
Every piece speaks of a TIDY exploration (`P1868Tidy`: `exists_tidy`, proved): the clause leaves the charts of the callers of kind 1 (cells of half a
layer) free, and in a tidy exploration they are the constant pole, so these callers have no length, source or target in any window. READ FIRST `P1868Defs`, `P1868Use`
(`joint_ae`: what holds for almost every sample; Pieces of others under their own names: `K13.FairCoins` (P1809), `K13.Gap6` to `K13.Gap8`, `P598.Gap1` to `Gap3`, `P701.Gap5`, `Gap6`, `Gap9`. Proved and put in: `P1602.Gap1`
(`P1817.rootPools_at`, with the clause `SharedMixed`), `P599.Gap1` to `Gap6`, `P701.Gap1`. `P1832.Gap0` cannot stand for `Installed` here: it asks for `MarksNear`, which is
known from `I01.P8_5_surface` only (`P1828.marksNear_of`), and that step uses `I01.U8_5_advance_actual`, for which this plan is made. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace CriticalFK.P1868
open K13 (frameOf)

/-- The pool of the directions (was `P1759.Gap2`; no change in the idea: neither charts nor ends nor ρ occur). (1) A number for every loop of J inside U, which reads the
loops of J in U only and is different for different loops: the least code (two rational points a, b; a finite union B of balls in U) such that this loop separates a and b, lies in B,
and is the only loop with this property. It exists: loops are disjoint and only finitely many separate a from b. For a shell the codes are read after the similarity.
(2) Pool: seed number k is uniform in [0,1/2) or [1/2,1) according to the direction of loop k, against a fixed reference (is infinity on the left), and fresh if no
loop has the number k. (3) `fresh`: `FairDirections`; loops in disjoint windows are different. (4) `moved`: loops of the zoomed field are the images (`S43.WholePlaneMobius` for
countably many similarities), directions from `SameWalls`; the kernels are then equal. (5) `shows`: loops in U agree in all copies (`S10.P6_1_local` for J, or read them
from the local field). Files: P1759Defs, P1759Law. -/
def Gap2 : Prop := ForLaws fun Λ => P1759.FairDirections (Λ.map frameOf) → P1759.DirectionPoolExists (Λ.map frameOf)

/-- Signed field on O from the directions in U (was `P1759.Gap3`). The copies have the same J on U, so the same loops and strands there. Only finitely many loops meet O and
leave U (diameters), with finitely many strands between O and the complement of U; the strands can be joined outside in finitely many ways. So on O there are finitely many
cases for "inside or outside" of these loops, and two directions each. A field with walls of parity false is the sum of ±2 height gaps over the loops around a point:
J' - J on O is a sum over loops in U (known), over the finitely many crossing loops (finitely many cases), and a constant modulo the period from the loops around O (finitely
many values). J' is now a colouring (`K13.paintSample`) of a draw of the companion kernel, clause `field`; the colour moves only the base level (two values).
Series: P203GenerationRecovery, `S10.U6_1h`; the law of J' is absolutely continuous to `S10.auxiliaryLaw` (P705, `paintedKernel`). TEST: small loops near the edge of U stay
unknown, therefore O and not U. -/
def Gap3 : Prop := ForLaws fun Λ => P1759.SignedLocal (Λ.map frameOf)

/-- Finite patterns of the callers (was `P1759.Gap4`). Within one class of J' on a window between V and U (and one class of the central ring), `S11.P6_11` gives finitely many patterns
for the callers which cross; callers inside are the same (a cell keeps its mean only if its base wall has the same level: finitely many levels, so refine the classes).
Boundary lengths in V: kinds 0 and 2 have ordinary charts (`K13.Realizes.charts`, `IsExploration.charts`), so the length is read from the real field near V and the domain there (S04,
`S07.P5_7a`; P227Portion, P227Perimeter); kind 1 has length 0 (`rim_half`; for charts which are not tidy the text is FALSE). `S11.P6_11` is about the law of the free field;
ours is only absolutely continuous and has the pool as further condition: use the atoms of the conditional law (`S11.U6_localVersions_atoms`), not infinite products. One caller for
domain, kind and side: a kind 2 cell can be found from two walls of one gasket, but then side and mean are the same and `Present` keeps one number. `LargeFinite`: walls are locally finite,
sweeps have a fine mesh (`S10.UniformActiveMesh`, `StageNullFamily`). P227Atlas has `pic_agree`, `pic_dom`, `pic_field`. Most doubtful piece. -/
def Gap4 : Prop := ForLaws fun Λ => P1759.LocalPatterns (Λ.map frameOf)

/-- Callers seen from a shell (was `P1759.Gap5`). J' is determined by its directed walls up to the base level (two values), so if the directed walls of u' are those of u after the
similarity, the lifts at the walls correspond up to a constant, and the sweeps, which read the field against its mean, give the same cells with the same kind and side (numbers of cells and
walls may change; `MovedCaller` does not compare them). Half layers under similarities: `S43.WholePlaneMobius` for the walls; for `S10.halfLayer` search first. Good set G: countably many
shells, one null set for each. Central loop: third clause of `RootAlike` with `K13.Realizes.central`. Boundary length, kinds 0 and 2: near the ring the real field of u' is the one of u after
the similarity plus a constant which depends on the shell only, so the lengths have the ratio r c (`S14.BoundaryRemeasure`); the real field of the exploration is the one of the input by
`K13.Realizes.real`. Kind 1: both sides are 0 (`rim_half`). -/
def Gap5 : Prop := ForLaws fun Λ => P1759.ShellCallers (Λ.map frameOf)

/-- Names (was `P1759.Gap6`). For level k of a spot take the callers with boundary length there (so never one of kind 1). Callers whose closure lies in level k+1 are ordered by
decreasing diameter (`LargeFinite`: finitely many above each size), then kind, side and a fixed Borel order of the domains; the others are finitely many and get odd numbers in an order of
their patterns; callers without length at level k get the name 0. The name reads domain, kind and side only, for a shell after the similarity, so `ShellCallers` gives `moved`.
`apart`: one caller for domain, kind and side (`LocalPatterns`). `agree`: take V = level K+2 in `LocalPatterns`, partners in both directions, and refine the classes by the finite order
of the crossing callers. Measurable: P206Coding, P227Measurable, clause `charts` of `K13.IsExploration`; almost everywhere is enough. No probability. Files: P1759Levels
(`inner_inside`, `inner_exhausts`, `level_shell`). -/
def Gap6 : Prop := ForLaws fun Λ => P1759.LocalPatterns (Λ.map frameOf) → P1759.ShellCallers (Λ.map frameOf) →
  ∃ N, P1759.IsNaming (Λ.map frameOf) N

/-- One coupling of two inputs with their explorations; no pools (was `P1602.Gap3`). The construction is that of `K13.PairBalls` (P1623) over the fields of `P701.Gap8` (balls of
radius ρ n about finitely many points, summed over n with weights): same loops, same colours of the sides, same directions, same central loop after the similarity (its chance is
positive on both sides), so J' is the same up to the similarity. Sources, targets and the root point ρ in the ring are the same points; those elsewhere may be drawn again, since lengths
changed in the balls; outside of the balls keep them, because the whole pieces of the chart (`SamePieces`) see them, and for large n the balls miss the finitely many points which a chart
uses. ρ has the length of the central loop on its blue side. The similarity fixes ∞, so the third mark stays on its side: `onRed` is kept. `SliceAlike` asks that blue goes to blue: by the
clause `field` the base level of J' is fixed by the colour of the first mark, so it is right as soon as the colours are kept. Callers of kind 1: nothing to do, all their points are the pole (`source_half`, `localTarget_half`; for charts which are not tidy the text is FALSE). New against
`K13.PairBalls`: the statement keeps the two explorations, the whole central loop and its colours; take the lemmas of P1623, not its text. Two inputs with one exploration show the
same tree: `K13.realizes_unique`. Files: P1602Ring, P701Gaps, P701Zoom, K13Unique; steps S43.WholePlaneMobius, S14.BoundaryRemeasure. -/
def Gap7 : Prop := SharedSlices

/-- Sources, targets and ρ for given names (`P1759.Gap7`, `K13.EndpointPools`, now for tidy explorations, else it is FALSE, and with the comparison `P1868.SliceAlike`). For every level k and name a the seeds give two
Poisson processes on the part of the rim in level k minus level k-1, rate = boundary length (for the shell c divided by the factor r c of `IsNaming.moved`, else the times of
infinitely many points are singular), places by a fixed Borel isomorphism of the sphere with [0,1]. A caller reads its source candidate from the first point of the first
process over all levels, and its targets in U, in order, from the second. A third process for ρ, at the name of the blue root caller
(`K13.rootCaller`), whose length measure gives the law of ρ; `SliceAlike` sends blue to blue, so the names agree. Reverse law: given the exploration the places are the targets in U in their ORDER; the times are drawn FRESH; do not use the times among
all targets. If source or ρ lies in U it is the first point, else the first point is fresh. `fresh`: clause `fresh` of `K13.IsExploration`; J is
independent of the exploration given the marked sphere (`P599.fieldInputLaw_eq`). `moved`: `P1868.SliceAlike`. `shows`: V lies in some level K (`inner_exhausts`), so finitely many levels
matter; refine the classes by "source in V", "ρ in V" for the finitely many crossing callers. Kind 1: source and targets are the pole in all copies. Files: P227PoolKernel, P1759Law (`peel`),
P1868Use (`joint_ae`). -/
def Gap8 : Prop := ForLaws fun Λ => ∀ N, P1759.IsNaming (Λ.map frameOf) N → EndpointPoolExists Λ

/-- The old text would give `Gap8`. -/
theorem Gap8_of_old (h : K13.EndpointPools) : Gap8 := fun Ω _ x hx q hq _ N hN => by
  obtain ⟨E, iE, hE⟩ := h Ω x hx q hq N hN
  obtain ⟨G, hG, hm⟩ := hE.moved
  exact ⟨E, iE, hE.fresh, ⟨G, hG, fun c i hc hi w hw w' hw' ha => hm c i hc hi w hw w' hw' ha.1⟩, hE.shows⟩

/-- `P1602.SamplePools` in its new text (the plan P1759) from its seven pieces. -/
theorem samplePools_plan (hF : CriticalFK.I01.FieldInputMeasurable) (h1 : CriticalFK.K13.FairCoins) (h2 : CriticalFK.P1868.Gap2)
    (h3 : CriticalFK.P1868.Gap3) (h4 : CriticalFK.P1868.Gap4) (h5 : CriticalFK.P1868.Gap5) (h6 : CriticalFK.P1868.Gap6)
    (h8 : CriticalFK.P1868.Gap8) : CriticalFK.P1868.SamplePools :=
  samplePools_of hF (fun Ω _ x hx q hq ht => h2 Ω x hx q hq ht (h1 Ω x hx q hq)) h3 fun Ω _ x hx q hq ht => by
    obtain ⟨N, hN⟩ := h6 Ω x hx q hq ht (h4 Ω x hx q hq ht) (h5 Ω x hx q hq ht)
    exact h8 Ω x hx q hq ht N hN

/-- The pools for the central loop (`P1602.Gap1` in its new text): PROVED from named steps. -/
theorem rootPools (hF : CriticalFK.S43.U6_1a) (hS : CriticalFK.S43.U6_1a_signs) (hC : CriticalFK.S02.CLE4SphereLaw)
    (hD : CriticalFK.S10.U6_1c_disk) (hR : CriticalFK.S10.U6_1c_removal) (h6 : CriticalFK.S10.P6_1) (h9 : CriticalFK.S08.P5_9)
    (s1 : CriticalFK.S44.Q13_chart) (s2 : CriticalFK.S44.Q13_fresh) (s3 : CriticalFK.S44.Q13_transport)
    (s4 : CriticalFK.S44.CritMap_exists) (s5 : CriticalFK.S44.Q13_trunk) (s6 : CriticalFK.S44.Q13_loops)
    (s7 : CriticalFK.S44.Q13_dense) : CriticalFK.P1868.RootPools :=
  fun _ _ _ hx hP => P1817.rootPools_at ⟨hF, hS, hC, hD, hR, h6⟩ ⟨s1, s2, s3, s4, s5, s6, s7⟩ h9 hx hP

/-- **`P557.Gap4`** from the two clauses, the pieces above, the open pieces of K13, P598 and P701, and named steps. -/
theorem Gap4_plan (hX : CriticalFK.P1868.Installed) (hM : CriticalFK.P1868.SharedMixed)
    (hF : CriticalFK.I01.FieldInputMeasurable) (h2 : CriticalFK.I01.L7_20_kernels_actual)
    (h4 : CriticalFK.I01.SurfaceBlockExtractionExists) (h5 : CriticalFK.I01.ChartsFromInput) (h6 : CriticalFK.I01.ChartCutBorel)
    (h7 : CriticalFK.I01.BlockReadoutBorel) (t1 : CriticalFK.S48.TreeExists) (t2 : CriticalFK.S48.FanTheorem) (t3 : CriticalFK.S02.T1_1)
    (r1 : CriticalFK.S43.U6_1a) (r2 : CriticalFK.S43.U6_1a_signs) (r3 : CriticalFK.S02.CLE4SphereLaw)
    (r4 : CriticalFK.S10.U6_1c_disk) (r5 : CriticalFK.S10.U6_1c_removal) (r6 : CriticalFK.S10.P6_1) (r7 : CriticalFK.S08.P5_9)
    (s1 : CriticalFK.S44.Q13_chart) (s2 : CriticalFK.S44.Q13_fresh) (s3 : CriticalFK.S44.Q13_transport)
    (s4 : CriticalFK.S44.CritMap_exists) (s5 : CriticalFK.S44.Q13_trunk) (s6 : CriticalFK.S44.Q13_loops)
    (s7 : CriticalFK.S44.Q13_dense)
    (a1 : CriticalFK.P598.Gap1) (a2 : CriticalFK.P598.Gap2) (a3 : CriticalFK.P598.Gap3)
    (a6 : CriticalFK.K13.Gap6) (a7 : CriticalFK.K13.Gap7) (a8 : CriticalFK.K13.Gap8)
    (c5 : CriticalFK.P701.Gap5) (c6 : CriticalFK.P701.Gap6) (c9 : CriticalFK.P701.Gap9)
    (g1 : CriticalFK.K13.FairCoins) (g2 : CriticalFK.P1868.Gap2) (g3 : CriticalFK.P1868.Gap3) (g4 : CriticalFK.P1868.Gap4)
    (g5 : CriticalFK.P1868.Gap5) (g6 : CriticalFK.P1868.Gap6) (g7 : CriticalFK.P1868.Gap7) (g8 : CriticalFK.P1868.Gap8) :
    CriticalFK.P557.Gap4 :=
  catalogue_of hF h2 c9 h4 hX hM
    (pooledShells_of hF (rootPools r1 r2 r3 r4 r5 r6 r7 s1 s2 s3 s4 s5 s6 s7) (samplePools_plan hF g1 g2 g3 g4 g5 g6 g8) g7)
    (choiceFromKnows_of h5 hF a1 a2 a3 a6 a7 a8) (P599.SharedCharts_plan (P1468.Gap1_of t1 t2) (P1469.Gap2_of t1 t2) (P1470.Gap3_of t1 t2)
      (P1471.Gap4_of t1 t2) (P1472.Gap5_of t1 t2 t3 r3 r7) (P1473.Gap6_of t1 t2 t3 r7)
      (K14.P599Gap8 t1 t2 t3 r3 r7) h6 h7) (P1620.Gap1_of h4 t1 t2) c5 c6

end CriticalFK.P1868
#print axioms CriticalFK.P1868.Gap4_plan
