import CriticalFK.S10StatementsSweepChart
import CriticalFK.S10DefsCrosscuts

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal
namespace CriticalFK.S10

/-- D6.6 canonical geometric clause, pp. 95–96. Interior full crosscuts
identify the new walls in a bounded caller chart. The intrinsic formulation
does not incorrectly quantify over field-selected boundary sources on one
probability-one event. from: U6.2a, U6.2b, L6.5, P6.1. -/
def D6_6_walls_canonical : Prop := ∀ᵐ J ∂auxiliaryLaw, ∀ W,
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
    (∀ b, CanonicalCrosscut N b →
      ∃ V, Occurs (walls true J) V ∧ b.trace ⊆ V.loop.trace) ∧
    ∀ V, DirectChild (walls false J) W s V →
      (HitByCanonicalCrosscut N V ↔
        ∃ i j, IsTerminal U c h (a ++ [i,j]) ∧
          V.loop.trace = frontier (onSphere (sweepNode U c h (a ++ [i,j])).domain))

/-- D6.6 first-fan readout, pp. 95–96. Every preselected countable ordinary
experiment reads exactly the intrinsic crosscut traces. Fresh conditional
fillings allow this statement to be iterated at random callers.
from: L6.5, D6_6_kernel. -/
def D6_6_fan_readout : Prop := ∀ U : Window, IsJordanWindow U → ∀ c : ℝ,
  ∀ x : ℕ → Sph, ∀ y : ℕ → ℕ → Sph,
    (∀ k, OrdinaryTargets U (x k) (y k)) →
    ∀ᵐ h ∂gffLaw U (fun _ => c * heightGap), ∀ k,
      Curve.trace '' {b | CanonicalCrosscut (rootNode U c h) b} =
        Curve.trace '' fanExcursions U (fan U c (x k) (y k) h)

/-- D6.6, pp. 95–96, active target. Canonical geometry, fresh kernels and
the correctly quantified ordinary first-fan interpretation.
from: D6_6_kernel, D6_6_walls_canonical, D6_6_fan_readout. -/
def D6_6_canonical : Prop := D6_6_kernel ∧ D6_6_walls_canonical ∧ D6_6_fan_readout

end CriticalFK.S10
