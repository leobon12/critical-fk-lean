import CriticalFK.S10StatementsSweepRepair

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal
namespace CriticalFK.S10

/-- D6.6, pp. 95–96, active charted geometric clause. The canonical fan
is drawn in a bounded Jordan plane chart of its base side. A side containing
the fixed coordinate pole must first be put in such a chart; its punctured
plane exterior has no half-plane chordal uniformization. Interior fan hits
also exclude the obsolete draft's already reached rim contacts.
from: U6.2a, U6.2b, L6.5, P6.1. -/
def D6_6_walls_charted : Prop := ∀ᵐ J ∂auxiliaryLaw, ∀ W,
  Occurs (walls false J) W → ∀ s : Side,
  IsJordanWindow (sideWindow W s) →
  ∀ P r, EnclosingParent (walls true J) (W.side s) P r →
  ∀ t : ℝ, (t = -1 ∨ t = 1) →
    sideHeight (actualLevel (liftAtWall J W) P) r = W.datum s + t * heightGap →
  let U := sideWindow W s
  let c := baseMean W s
  let h := baseField J W s
  (∀ n, pt '' drawnHalfLayers U c h n ⊆ sideCarpet (walls false J) W s) ∧
  ∀ a : List ℕ, Even a.length → (sweepNode U c h a).present = true →
    (sweepNode U c h a).active = true →
    let N := sweepNode U c h a
    (∀ i, (sweepNode U c h (a ++ [i])).present = true →
      (sweepNode U c h (a ++ [i])).mean = c - restartSign U c t h a →
        ∃ V, Occurs (walls true J) V ∧
          V.loop.trace = frontier (onSphere (sweepNode U c h (a ++ [i])).domain) ∧
          (V.loop.trace ∩ frontier (onSphere N.domain)).Nonempty) ∧
    ∀ x y, OrdinaryTargets N.domain x y →
      (∀ b ∈ fanExcursions N.domain (fan N.domain N.mean x y N.field),
        ∃ V, Occurs (walls true J) V ∧ b.trace ⊆ V.loop.trace) ∧
      ∀ V, DirectChild (walls false J) W s V →
        (HitByFirstFan N x y V ↔
          ∃ i j, IsTerminal U c h (a ++ [i,j]) ∧
            V.loop.trace = frontier (onSphere (sweepNode U c h (a ++ [i,j])).domain))

/-- Active D6.6 target, with the paper's bounded caller chart explicit.
from: D6_6_kernel, D6_6_walls_charted. -/
def D6_6_charted : Prop := D6_6_kernel ∧ D6_6_walls_charted

end CriticalFK.S10
