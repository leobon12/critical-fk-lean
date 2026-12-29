import CriticalFK.S44StatementsField
import CriticalFK.S44DefsTree
import CriticalFK.S11DefsEnrichment

/-! S44, statements 7: the nodes of the tree of a caller. `S44.P5_7` speaks of roots of ONE length, of fractions
which are attached to rational probes, and about the nodes it gives the raw geometry, not the field. The callers of S11 have random
lengths, their fractions are attached to the jump labels (`S11.jumpStates`), and the comparison of two charts needs the fields at the
nodes. Texts of P231 (`P231Clause.lean`, `P231TreeSame.lean`). `P5_7` stays as it is; `R_jumpNodes` is a further input of C6.15-future. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S44
open S07 (LaunchState freshMarked branchPath)

/-! ## The tree with the words of `S11.jumpDescend`, `S11.jumpStates` -/

def launchDescend (u : S07.Node → ℝ) : S07.Node → Option LaunchState → S07.Node → Option LaunchState
  | _, none, _ => none
  | _, some s, [] => some s
  | v, some s, k :: rest =>
    match S11.jumpChild s.branch k with
    | none => none
    | some ch => launchDescend u (v ++ [k]) (some (childLaunch s ch (u (v ++ [k])))) rest

def launchStates (d : S05.D) (c : ℝ) (J : Fld dWin) (u : S07.Node → ℝ) : S07.Node → Option LaunchState :=
  launchDescend u [] (some (initialLaunch (freshMarked d (u [])) c J))

/-! ## Roots of random length -/

/-- A law of root lengths. -/
def LengthLaw (ρ : Measure ℝ) : Prop := IsProbabilityMeasure ρ ∧ ∀ᵐ l ∂ρ, 0 < l

/-- A critical disk of random length with a fresh scalar field. -/
def rootMix (ρ : Measure ℝ) (c : ℝ) : Measure (S05.D × Fld dWin) := (ρ.bind (S05.K 2)).prod (gffLaw dWin fun _ => c)

/-- The same with a fraction for every node. -/
def treeMix (ρ : Measure ℝ) (c : ℝ) : Measure ((S05.D × Fld dWin) × (S07.Node → ℝ)) := (rootMix ρ c).prod S07.freshTreeUniforms

/-- The launch at the node `a` (list of jump labels). -/
def nodeAt (c : ℝ) (a : S07.Node) (w : (S05.D × Fld dWin) × (S07.Node → ℝ)) : Option LaunchState := launchStates w.1.1 c w.1.2 w.2 a

/-- Its branch. -/
def nodeBranch (c : ℝ) (a : S07.Node) (w : (S05.D × Fld dWin) × (S07.Node → ℝ)) : S07.CriticalBranch :=
  match nodeAt c a w with
  | some st => st.branch
  | none => S07.emptyBranch S05.D (S07.parentComponent (S07.geometricMarks 0 0))

/-- **The nodes of the jump tree, root of random length.** First clause: laws of the branch, as in `TreeMarkedLaw` (with the trivial past).
Second: at every node the pair (marks, field) has each measurable almost sure property of a fresh field with the constant of the node;
`NodeGeometry` is the case of properties of the geometry. Third: the constants, as in `Q13_constant`. -/
def JumpNodes (ρ : Measure ℝ) (c : ℝ) : Prop :=
  (∀ a : S07.Node, let μ := (treeMix ρ c).restrict {w | (nodeAt c a w).isSome}
    AEMeasurable (nodeBranch c a) μ ∧
    (∀ᵐ w ∂μ, S07.MatchedJumps (nodeBranch c a w) ∧ S07.CornerRegular (branchPath (nodeBranch c a w))) ∧
    S07.FullMarkedLaw μ (nodeBranch c a) ∧ S07.MarkedPastLaw μ (nodeBranch c a)) ∧
  (∀ R : Set (ℝ × ℂ × ℂ × Fld dWin), MeasurableSet R →
    (∀ b x y, GoodMarks x y → ∀ᵐ J ∂gffLaw dWin (fun _ => b), (b, x, y, J) ∈ R) →
    ∀ᵐ w ∂treeMix ρ c, ∀ a st, nodeAt c a w = some st →
      (st.constant, st.branch.parent.disk.2, st.branch.parent.target, st.auxiliary) ∈ R) ∧
  ∀ᵐ w ∂treeMix ρ c, ∀ a st, nodeAt c a w = some st → ∀ j ch, st.branch.exploration.offspring j = some ch →
    inheritedConstant st ch = cutConst st.constant ch

/-- **The nodes of the tree of a caller** (p. 63: "continue in the resulting components with the signed exploration Markov law"), for every law of
the root length. Owner P475; user P231 (`CritFuture_of`), S14.
from: Q13_fresh, Q13_transport, Q13_constant, R_coupling, P5_3_mixed; the same induction as for R_marked and R_nodes: at a node the field is free
with the constant of the node, given disk, marks and all ancestors; one more step uses Q13_fresh. -/
def R_jumpNodes : Prop := ∀ ρ, LengthLaw ρ → ∀ c : ℝ, JumpNodes ρ c

end CriticalFK.S44
