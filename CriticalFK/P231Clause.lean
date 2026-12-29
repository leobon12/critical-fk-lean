import CriticalFK.P231TreeSame
import CriticalFK.S44DefsTree

/-! P231: the clause of P5.7 which C6.15-future needs in addition.
The new `S44.P5_7` speaks of roots of ONE length and of fractions which are attached to rational probes; about the nodes it gives
the raw geometry, not the field. The callers of S11 have random lengths, their fractions are attached to the jump labels
(`S11.jumpStates`), and the comparison of two charts needs the fields at the nodes. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P231
open S07 (LaunchState Node freshMarked branchPath)

/-- A law of root lengths. -/
def LengthLaw (ρ : Measure ℝ) : Prop := IsProbabilityMeasure ρ ∧ ∀ᵐ l ∂ρ, 0 < l

/-- A critical disk of random length with a fresh scalar field. -/
def rootMix (ρ : Measure ℝ) (c : ℝ) : Measure (S05.D × Fld dWin) := (ρ.bind (S05.K 2)).prod (gffLaw dWin fun _ => c)

/-- The same with a fraction for every node. -/
def treeMix (ρ : Measure ℝ) (c : ℝ) : Measure ((S05.D × Fld dWin) × (Node → ℝ)) := (rootMix ρ c).prod S07.freshTreeUniforms

/-- The launch at the node `a` (list of jump labels). -/
def nodeAt (c : ℝ) (a : Node) (w : (S05.D × Fld dWin) × (Node → ℝ)) : Option LaunchState := launchStates w.1.1 c w.1.2 w.2 a

/-- Its branch. -/
def nodeBranch (c : ℝ) (a : Node) (w : (S05.D × Fld dWin) × (Node → ℝ)) : S07.CriticalBranch :=
  match nodeAt c a w with
  | some st => st.branch
  | none => S07.emptyBranch S05.D (S07.parentComponent (S07.geometricMarks 0 0))

/-- **The nodes of the jump tree, root of random length.** First clause: laws of the branch, as in `S44.TreeMarkedLaw` (with the trivial
past). Second: at every node the pair (marks, field) has each measurable almost sure property of a fresh field with the constant of the
node; `S44.NodeGeometry` is the case of properties of the geometry. Third: the constants, as in `S44.Q13_constant`. -/
def JumpNodes (ρ : Measure ℝ) (c : ℝ) : Prop :=
  (∀ a : Node, let μ := (treeMix ρ c).restrict {w | (nodeAt c a w).isSome}
    AEMeasurable (nodeBranch c a) μ ∧
    (∀ᵐ w ∂μ, S07.MatchedJumps (nodeBranch c a w) ∧ S07.CornerRegular (branchPath (nodeBranch c a w))) ∧
    S07.FullMarkedLaw μ (nodeBranch c a) ∧ S07.MarkedPastLaw μ (nodeBranch c a)) ∧
  (∀ R : Set (ℝ × ℂ × ℂ × Fld dWin), MeasurableSet R →
    (∀ b x y, S44.GoodMarks x y → ∀ᵐ J ∂gffLaw dWin (fun _ => b), (b, x, y, J) ∈ R) →
    ∀ᵐ w ∂treeMix ρ c, ∀ a st, nodeAt c a w = some st →
      (st.constant, st.branch.parent.disk.2, st.branch.parent.target, st.auxiliary) ∈ R) ∧
  ∀ᵐ w ∂treeMix ρ c, ∀ a st, nodeAt c a w = some st → ∀ j ch, st.branch.exploration.offspring j = some ch →
    S44.inheritedConstant st ch = S44.cutConst st.constant ch

/-- **The new clause of P5.7.** -/
abbrev JumpNodeClause := S44.R_jumpNodes

end CriticalFK.P231
