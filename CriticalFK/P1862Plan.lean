import CriticalFK.P1862Main
import CriticalFK.P1862Transfer
import CriticalFK.P1862Ctx

/-! P1862, plan for `P1832.Gap5`. Proved: two good tours with one scene show the same (`P1862Main.Gap5_of_good`), the descent which finds every loop
(`P1862Descent.found`), the transfer from fresh disks to callers (`P1862Transfer.transfer`), the context of a fresh disk (`P1862Ctx.fresh_ctx`).
Open: that a typical tour is `Good`, cut into six independent pieces: three on tours, three on fresh disks. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1862
open I01 P704 K13 P1832
open S10 (MarkSample heightGap)

/-- WALLS. The false walls of the signed field of a typical exploration are the loops of its sphere, each once, disjoint, and callers of kind 0 are their sides.
Idea: by the clause `field` of `K13.IsExploration` the pair (surface, auxiliary field) is painted from `I01.fieldCompanionKernel`; repeat `P1761.painted_fits` and
`P1761.walls_are_loops` (`P1761Loops`, there for `IsSurface .free`) for every probability measure with `OnSphere` (absolute continuity to `P701.sphereLoops` comes from
`OnSphere`); see also `P705Paint`, `K13Law.fieldPair_eq`. `side`: `P1761Sides` and `Met` with the clause `shown`; a wall other than the central one is disjoint from it, so its side
away from it is disjoint from the central loop. `blue`: `Realizes.central` and the colour in `I01.paintSample` (`P705.blue_bit`). `mass`: root regions are open and not empty, and the area
charges open sets. Only sets which are Borel in (surface, field) may be moved through `field`. The inputs of `P1761.WallInputs` may be used as hypotheses. -/
def Gap1 : Prop := Typical WallFacts

/-- LAYER. An inner side of a loop which lies properly inside the region of a caller lies in one cell of the full layer of its disk.
Idea: loops of the sphere are walls (this may be proved again for what is needed, or ask for `Gap1` as hypothesis); a wall inside the disk of a caller with fresh field does
not cross the full layer, because the layer is a union of level lines of the same field: `P227ChartLayer`, `P227ChartLayerAe.layers_ae` (layers in the chart), `P215FullCells`,
`P211Sides`, `P211Walls` (`ae_ctx`), `P231Cells` (`ae_fair`, `terminal_wall`, `active_not_wall`), for all callers at once by the second clause of `K13.BirthMarginal`.
So the open connected inner side avoids the layer or contains a part of it; the second is impossible since the layer is connected to the rim and the side is not the whole region. -/
def Gap2 : Prop := Typical InLayer

/-- DEPTH AND HEIGHTS. Around an inner side there are only finitely many different regions of met callers, and the heights of met callers are integers.
Idea: the joint law of the signed field is absolutely continuous to `I01.auxiliaryLaw` (clause `field`; the paint adds at most half a period, `P1761.flip_eq`, `P644`). Then
`P220Reach` (`between_finite`, `depth_finite`) and `P223Walls` (`GoodJ`, `ae_goodJ`, `nested`) give that only finitely many callers lie between the root and a fixed open set;
every inner side is open and not empty and so contains one of countably many small balls. Heights: `P211.mean_int` (`P211Walls`). -/
def Gap3 : Prop := Typical fun r => FewRegions r ∧ ∀ n, Met r.2.1 n → ∃ k : ℤ, height r n = k

/-- PIECES AND CELLS. For a fresh disk each cut off disk is a proper part of the disk, and a cell of the full layer lies inside or outside of it; equality only at a positive jump.
Idea: `P1862Ctx.fresh_ctx` gives `P212.Ctx`. The cut off disk is the piece of the complement of the found set (as in the proof of `P212.Ctx.converse`, `P212Capture`); it avoids the
found set, which meets the disk, so it is a proper part (`P212.off_born`). A full cell is connected and avoids the found set (`P212.cell_free`), so it lies in one piece
(`P212.piece_max`). Equality: the found loop is the rim of a cell, `P212.Tour.loop_birth` makes the birth positive, and positive birth means positive jump
(`S07.MatchedJumps`, `P229Match.component_jump`). `MatchedJumps` is an almost sure fact of one critical branch; if the set is not measurable move it by the mixtures of `P231Transfer`,
`P231BranchGood.ae_branch`, or by `P1863Law` (`exists_version`). -/
def Gap4 : Prop := OnFresh fun m c h => (∀ j e k, Piece m c h j e k → S10.childDomain k ⊆ Metric.ball 0 1 ∧ S10.childDomain k ≠ Metric.ball 0 1) ∧ CellsKept m c h

/-- NESTING. If the target i stays on the negative disk which the branch j cuts off at the time t, then everything which the branch i cuts off after t lies in this disk.
Idea: both branches agree in their increments until their targets are separated (`S07.CompatibleBranches`, `S07DefsContinuations`; `P228Disk.returns_fixed_of`, `P474Targets`,
`P166Repair`; countably many targets: `S07.CountableContinuation`, `fixed_list`). `Stay` says by lengths that the separation is the jump at t: the side path of j jumps over the length
between the targets, so the target i lies on the rim of the cut off disk. From t on the branch i runs in the closure of this disk (`P112Basic.comp_sub`, `comp_max`,
`P112Parent.target_spec`), and its later pieces are components of the complement of its trace inside this disk. The case i = j does not occur, since then the length is 0.
Uses `P1862Ctx.fresh_ctx` for the marks and the regularity. -/
def Gap5 : Prop := OnFresh fun m c h =>
  ∀ i j e e' k k', Piece m c h j e k → ¬0 < S07.sideJump (S07.branchPath (br m c h j)) e.2 e.1 → Stay m c h j e i → e.1 < e'.1 →
    Piece m c h i e' k' → S10.childDomain k' ⊆ S10.childDomain k

/-- NO INFINITE CHAIN. No open set stays for ever in the negative disks which are cut off one after the other, when the first staying target is the next goal.
Idea: `P1862Ctx.fresh_ctx` gives `S10.UncapturedMesh` (`S10DefsCapture`): a negative disk which one of the first n lines cuts off, which no one of these n lines touches
(`S10.Untouched`) and which has an open interval of targets on its rim (`S10.originalTargets`) has small diameter for large n. In a chain the goals g l strictly increase from l = 1 on:
who stays on the disk k (l+1) stayed on k l before, and the goal does not stay on its own disk (its length is 0). Take n = g (l+1): j = g l < n cuts off k l; no line i < n enters
k l, because i does not stay there, so it runs with the line g l beyond the cut or left it before (`P212.Ctx.tested`, `P212.apart_found`, `P212.piece_one`). A target stays, so the
rim contains an interval of targets. `b.positive = false` comes from the sign of the jump (`S07.MatchedJumps`, `P229Match.component_jump`). So the diameters tend to 0, but an open set O
which is not empty has positive diameter. Prove what is needed of the nesting for this chain directly, or take `CriticalFK.P1862.Gap5` as a hypothesis. -/
def Gap6 : Prop := OnFresh NoChain

/-- A typical tour is good. -/
theorem good_of (hL : CriticalFK.S04.L4_4_limit) (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) (h4 : Gap4) (h5 : Gap5) (h6 : Gap6) : Typical Good := by
  intro Λ q a b hq
  filter_upwards [hq.shown, h1 Λ q a b hq, h2 Λ q a b hq, h3 Λ q a b hq, transfer hL h4 Λ q a b hq, transfer hL h5 Λ q a b hq,
    transfer hL h6 Λ q a b hq] with r s w l f p4 p5 p6
  refine ⟨s, w, l, f.1, fun n hn => ?_, fun n hn => ?_, fun n hn => ?_⟩ <;> obtain ⟨k, hk⟩ := f.2 n hn
  · exact ⟨(p4 n hn k hk).1, p5 n hn k hk⟩
  · exact p6 n hn k hk
  · exact (p4 n hn k hk).2

theorem Gap5_plan (hC : CriticalFK.S02.CLE4SphereLaw) (hL : CriticalFK.S04.L4_4_limit) (h1 : CriticalFK.P1862.Gap1) (h2 : CriticalFK.P1862.Gap2)
    (h3 : CriticalFK.P1862.Gap3) (h4 : CriticalFK.P1862.Gap4) (h5 : CriticalFK.P1862.Gap5) (h6 : CriticalFK.P1862.Gap6) : CriticalFK.P1832.Gap5 :=
  Gap5_of_good hC (good_of hL h1 h2 h3 h4 h5 h6)

end CriticalFK.P1862
#print axioms CriticalFK.P1862.Gap5_plan
