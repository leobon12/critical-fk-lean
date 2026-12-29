import CriticalFK.P1193Canon
import CriticalFK.S48StatementsStep

/-! P1193: `P564.Gap5` from five independent pieces and `S48.TreeExists`. Proved already: the limit laws of single
entries for all depths give the canonical kernel (`P1193.Gap5_of_claims`, P1193Canon). -/
noncomputable section
namespace CriticalFK.P1193

/-- Limit law of a FRESH entry (`FreshLimit`, P1193Defs), given a tree space. `freshDisk (some n)` is `S48.fanLaw n`. Take the
limit fan and the coupling of `S48.fan_all` (inputs proved: P655.FanStart_of, P1172.fanStep, P652.FanExists_of); node by node the
finite tree converges almost surely by P661 (`P661Node.callerNode_tendsto`, `nodeLim`, `treeLim`, from `CallerNear`), measurable by
P655.FanMeasurable_of; then dominated convergence, and subsequences (`tendsto_of_subseq_tendsto`). Sign and direction of
the ROOT are prescribed by the mode: write them over both roots, and show that no other node reads the coin
of the loop of the anchor (`P564.entryTape`, first case) nor the sign. -/
def Gap1 : Prop := S48.TreeExists → FreshLimit

/-- First step of a finite inherited entry with a FIXED label list (`FiniteBranch`, `Splits`, P1193Defs). The target is the slot
`aim n m`; disk and all other seeds do not depend on the list, so the word is a peeling with the split `splitAt n m`, and given it the
fillings and raw child tapes are fresh: methods of P955.Gap1_of, P800.Gap2, P1228 (there for a random root list; condition on the first
target, or repeat with a fixed one). Replay of a child inside of its own joined disk: P843.Gap6_of, P843Replay.raw_entries, P659
(CallerRel, Across), P957Match. Slots of the kept labels: P1230Slots (`keeps_iff`, `trace_state`, `mem_bridgeList`), P1230Board.place,
P799.BridgeBoundaries. Order by size: `P909.pick`. Volumes: P483Volumes.kids_volume. -/
def Gap2 : Prop := FiniteBranch

/-- Limit of words, sizes and modes at the first step (`RootLimit`, P1193Defs). `u` is the first label of `m` which is inside; `aim/n → u`
because finitely many labels are outside before it. Coupling of the words with the corner path at a deterministic split: P163.L5_10_of
(`S08.LocalCoupling`), late part and lifetimes P658.FiniteLifetime, ranks and sizes P662.FanJumpSizes_of and P1230Rank (`Near.pick_eq`).
Modes: pointwise as in P1230 (`P1230Low.kept_near`, `land_ne`, `Window`, `Step`), strict swallowing P164.P5_11a_of; the ends of the arc of
labels of a child converge by the convergence of `entryExtra (m' j)` and density. `K i v` is the explicit limit mode: labels in the window of the
child in its coordinate, 1 outside, or fresh with the sign of the jump. -/
def Gap3 : Prop := RootLimit

/-- Area at EVERY split (`SplitArea`, P1193Defs), given a tree space. Root node of the tree space: area of the disk is the sum of the areas of
the pieces, pieces independent and unit, target uniform and independent of the disk (`S48.TargetFree`, IsDiskTree; area law P483.volume_limit
and `S03.exponentialLaw`): the claim for almost every `u`. For every `u`: Markov property of the corner path at a small time η, the split
there has an absolutely continuous law, use the claim there; or use the finite inequality (P483Volumes.kids_volume) at the split
`⌊un⌋`, which gives `≤` in law, and equality of the Laplace transforms for almost every split with continuity in `u`.
Measurability: P156.measurable_jumpSize, P908Rim.bySize_eq. -/
def Gap4 : Prop := S48.TreeExists → SplitArea

/-- Induction on the depth, measure theory only. Carry the root area along: claim C(d) for the tree cut at depth `d` with the root
area kept at `d = 0` (area alone: P483.volume_limit in the unit `pairAreaUnit P`). Kernel of C(d): repeat P1193One and P1193Law
with the cut law (`extend_laws`, `regular_gdelta`). Step, inherited entry: subsequence and coupling of RootLimit; for a fixed coupled word the
children are independent (FiniteBranch), so `P1193.joint` and dominated convergence give root node without area and the first `k` children
jointly (path and lifetime: P661.sidesPath_tendsto, lifetime_tendsto). Root area: it is at least the sum of the areas of `k` children, and its
limit law is the law of the full sum (SplitArea); so in the bounded coordinate `ENNReal.orderIsoUnitIntervalBirational` the difference tends to 0 in
mean (method of P483.StepArea), test with Lipschitz functions. Fresh entry: FreshLimit. -/
def Gap5 : Prop := FreshLimit → FiniteBranch → RootLimit → SplitArea → ∀ d, Claim d

theorem Gap5_plan (hT : S48.TreeExists) (h1 : CriticalFK.P1193.Gap1) (h2 : CriticalFK.P1193.Gap2)
    (h3 : CriticalFK.P1193.Gap3) (h4 : CriticalFK.P1193.Gap4) (h5 : CriticalFK.P1193.Gap5) : CriticalFK.P564.Gap5 :=
  Gap5_of_claims (h5 (h1 hT) h2 h3 (h4 hT))

#print axioms Gap5_of_claims
#print axioms Gap5_plan
end CriticalFK.P1193
