import CriticalFK.P967Contain
import CriticalFK.P967Disks
import CriticalFK.P967Cut
import CriticalFK.P967Reference

/-! P967: PLAN of `P551.Gap6`. Proved in `P967Box`, `P967Parts`, `P967Joint`, `P967Primary`, `P967Actual`:
products, absent nodes, bounded coordinates, single laws, maps without a measurability proof, the primary
tree. Proved in `P967Query`, `P967Contain`, `P967Disks`, `P967Cut`: everything between the gaps.
Proved in `P967Swap`, `P967Reference`: the disks of the reference are critical and fresh. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P967
open I01

/-- THE WALK ALONE, uniformly over all splits of perimeter at most K P. No limit law is
needed. (1) For each m let y be the path stopped when the side sum first drops below δP, δ = δ(m). Up to
there the weight of a word is the raw weight times f(end)/f(start) ≤ C (K/δ)² (`S08.E5_1`, square bounds of
`P483.exists_square`), so `P1506.walk_tight` with η δ²/(C K²) gives a compact set K_m for y; a stop at an
unbounded time is harmless by `P1506.stops_compact` and `P1264.compact_of_stopped`. (2) After the stop
the side sum stays below 2^(-m) P outside of mass C (2^m δ)² (`P483.dip_sum`, `P483.prefix_le`, for every
split). (3) Paths which are for every m uniformly 2^(-m)-close to K_m lie in one compact set: this needs
completeness of the local J1 metric with logarithmic slopes (`GMCTilings.CadlagPath`, files
`Skorokhod/Metric`, `TimeChange`; infinite composition of time changes). The splits must not be pinched (P1661). PROVED: `P1661.Gap1_of`. -/
def Gap1 : Prop := RoutesTight

/-- WORD OF A NODE GIVEN ITS SPLIT. Exact and finite, no asymptotics. Induction on the
address. The root of tree k has a deterministic source and window, or a fresh source; its word given the
split is the peeling word: proof of `S48.WordGivenNumbers` (`P657`, `S48.CallerExplores`, `P1172`) with a
general window. Detached disks are critical and fresh given the record of the parent (`S08.L5_10b`,
`S48.FiniteFresh`); the rank of a child is a function of the record, since `callerChildren` sorts by
perimeter only, stably. TRAP: the survivor (`terminalCaller`) is NOT critical, it is conditioned to have no
admissible step (`S48.haltLaw`). For perimeter at most M there are finitely many splits, each halts with
positive probability, hence the constant C; larger ones are excluded by `SurvivorAbove`. -/
def Gap2 : Prop := WordsDominated

/-- SIZES OF NODES. Uniform in the perimeter n of the disk. A child of a face step has
perimeter above L n with mass of order 1/L² (weights f of `S08.E5_1`; `P483.exists_square` for the whole
route). A survivor above M at rank i: then at most i+1 detached disks are larger than the survivor. Large n:
the survivor is o(n) (`P483.TailSmall_of`, and pinched splits have small mass, because windows are fixed
intervals, single slots at a fixed relative place, or inherited sublists), while there are more than
i+1 disks above ε n (jumps of `S07.cornerLaw`, coupling `S08.L5_10`). Small n: finitely many laws, each has
small tails, so M is chosen last. The splits of nodes with a target are not pinched (clause added after P1661). Induct on the address; may use `Gap2` or `S48.FanBranch` (proved). -/
def Gap3 : Prop := SizesGood

/-- DISKS OF THE ACTUAL MAP. An upper bound only. All cuts of a mosaic are made by clocks
or by the r-th large jump, so they are stopping rules (`mosaicCaller`, `requestStep`): at the k-th step of a
caller the survivor and the detached disk are critical given the past. Sum over the steps: a terminal has one
stopping step, or one per large jump; an entry of a sweep has one place for each rank, and ranks read
perimeters only. For a bounded number of marks (`P551.rankBox_finite`, `P967.chart_le`) the sum is at most C,
outside of mass η where a caller has many large jumps. The seeds of the map inside of the disk are fresh
(`P1118.Gap5_repaired_of`, `P1302.fresh`, `P562.Gap5`). A stop `.beforeJump` of a terminal would be a
counterexample; `MosaicPiece.Separate` excludes it. No separability of the chart is used, and
`U7_4_exhaustion_actual` must not be used: it needs the block extraction, hence this lemma. -/
def Gap4 : Prop := PayloadDisks

/-- NODES OF THE CUT ARE NODES OF THE PRIMARY TREE. `mosaicCaller` is `finiteCaller` at an
address which is bounded outside of small mass (`P1311Match`, `P1311Times`: a large jump has a bounded size
rank, because the path of the parent converges, `PrimaryLabels`). An entry of a sweep is a child of this
caller, its rank among all children is bounded since its perimeter has a positive limit (sweeps have
positive limiting duration). After a stop the callers below the first step are the later children of the same
caller: same target (the first target survives), same steps, sublist of ranks. Compare PATHS only: the
rerooting `EmbeddedDisk.rerootAt` changes the caller as a structure. A terminal with `last = 0` is the caller
itself. Named steps allowed as hypotheses: none needed; `S48.FanBranch`, `S48.CallerExplores` are proved. -/
def Gap5 : Prop := CutAddresses

/-- ROOTS OF STOPPED TERMINALS. The path of the root is the path of a node of the primary
tree after a stopping time (same frames, `P661.callerSides_run`). By the bounded addresses of the callers
(as in the previous gap) finitely many paths converge almost surely in J1 (`PrimaryLabels`). A marked time is
independent of them and uniform, so it is no jump time of the limit; for `.afterJump` the discrete time is the
matched jump time, and the path from there on converges as well. Shifted paths then converge almost surely
along the scales, so `P967.held_of_ae` applies after the bound `P967.chart_le` for each of the finitely many
rank vectors (`P551.rankBox_finite`). `.beforeJump` is excluded by `MosaicPiece.Separate`. -/
def Gap6 : Prop := TerminalRoots

/-- The plan. -/
theorem Gap6_plan (h1 : CriticalFK.P967.Gap1) (h2 : CriticalFK.P967.Gap2)
    (h3 : CriticalFK.P967.Gap3) (h4 : CriticalFK.P967.Gap4) (h5 : CriticalFK.P967.Gap5)
    (h6 : CriticalFK.P967.Gap6) : CriticalFK.P551.Gap6 :=
  have hq := QueryPaths_of h1 h2 h3
  ⟨fun hb => ReferenceTight_of (ReferencePaths_of hq ReferenceDisks_of hb) hb,
    fun hb => ActualTight_of (PayloadPaths_of hq h4 hb) (CutPaths_of h5 h6) hb⟩

#print axioms Gap6_plan
end CriticalFK.P967
