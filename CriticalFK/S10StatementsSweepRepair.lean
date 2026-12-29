import CriticalFK.S10StatementsWalls

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal
namespace CriticalFK.S10

/-- Actual new hit: a first-fan full crosscut meets the wall in the OPEN
caller. Including the rim here would count previously reached terminal walls. -/
def HitByFirstFan (N : HalfNode) (x : Sph) (y : ℕ → Sph) (V : Wall) : Prop :=
  ∃ a ∈ fanExcursions N.domain (fan N.domain N.mean x y N.field),
    (a.trace ∩ V.loop.trace ∩ onSphere N.domain).Nonempty

/-- D6.6, pp. 95–96, repaired geometric clause. Original draft's whole-rim
intersection was false at recursive returns
from: U6.2a, U6.2b, L6.5, P6.1. -/
def D6_6_walls_repaired : Prop := ∀ᵐ J ∂auxiliaryLaw, ∀ W,
  Occurs (walls false J) W → ∀ s : Side,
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

/-- Active replacement for D6.6. from: D6_6_kernel, D6_6_walls_repaired. -/
def D6_6_repaired : Prop := D6_6_kernel ∧ D6_6_walls_repaired

end CriticalFK.S10
