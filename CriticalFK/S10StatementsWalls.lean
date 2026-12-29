import CriticalFK.S10DefsComparison
import CriticalFK.S10StatementsReconstruction

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal
namespace CriticalFK.S10

/-- U6.1h, pp. 91–92. Same-parity penetration and full BTLS uniqueness make
the conditional PHYSICAL wall configuration a point mass, with a measurable
atom. Enumeration and side-root choices are quotiented out, rather than being
mistaken for further randomness of the walls.
from: U6.1b, U6.1c, L6.2, L6.3, L6.4; X-ASW-BTLS. -/
def U6_1h : Prop := ∀ p : Bool,
  WallMapSpec p (walls p) ∧
  (∀ᵐ J ∂auxiliaryLaw,
    (wallKernel p J).map configuration = Measure.dirac (configuration (walls p J))) ∧
  ∀ᵐ J ∂auxiliaryLaw, ∀ᵐ pair ∂(wallKernel p J).prod (wallKernel p J),
    SameSystem pair.1 pair.2 ∧
    ∀ W V, Occurs pair.1 W → Occurs pair.2 V → W.loop ≠ V.loop →
      Disjoint W.loop.trace V.loop.trace

/-- Local determination in the paper's countable conditional experiment.
from: U6.1b, U6.1h, L6.2
(Campbell/resampling identity). -/
def P6_1_local : Prop := ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω),
  IsProbabilityMeasure P → ∀ U : Window, ∀ J : ℕ → Ω → AuxiliaryField,
    CountableExtensions P U J →
      ∀ᵐ ω ∂P, ∀ m n : ℕ, ∀ p : Bool,
        SameLocalWalls (onSphere U) (walls p (J m ω)) (walls p (J n ω))

/-- The actual-lift contact rule, not merely equality modulo the period.
from: L6.3, L6.4, U6.1h. -/
def P6_1_geometry : Prop := ∀ᵐ J ∂auxiliaryLaw,
  CompatibleSystem J (walls false J) (walls true J) ∧
  CompatibleSystem J (walls true J) (walls false J) ∧
  ∀ p : Bool, ValidSystem p (walls p J)

/-- Independence includes the surface, its marks, area and metric jointly.
The general statement applies to every independent surface input law.
from: U6.1h (measurable wall maps). -/
def P6_1_independent : Prop := ∀ (X : Type) [MeasurableSpace X] (P : Measure X),
  IsProbabilityMeasure P →
    IndepFun Prod.fst (fun x : X × AuxiliaryField => (x.2, walls false x.2, walls true x.2))
      (P.prod auxiliaryLaw)

/-- P6.1, pp. 86–87,91–92. The two parity CLE4 systems have the signed Palm
law, are determined by J, agree under sampled local resampling, and obey the
noncrossing/actual-side-mean rule.
from: U6.1b, U6.1h, P6_1_local, P6_1_geometry, P6_1_independent. -/
def P6_1 : Prop := U6_1b ∧ U6_1h ∧ P6_1_local ∧ P6_1_geometry ∧ P6_1_independent

/-- U6.2c, p. 95. Opposite parity walls cannot share a nontrivial open arc;
isolated and Cantor contacts are not excluded. Distributional trace comparison
uses the same physical side and the same real lift.
from: U6.1f, P6.1. -/
def U6_2c : Prop := ∀ᵐ J ∂auxiliaryLaw, ∀ W V,
  Occurs (walls false J) W → Occurs (walls true J) V →
    ¬ ∃ a : Curve, a.Simple ∧ a.Nontrivial ∧ a.openTrace ⊆ W.loop.trace ∩ V.loop.trace

/-- U6.2b, pp. 94–95. A first opposite-parity penetrating parent has adjacent
mean, and its restricted carpet is the canonical asymmetric two-valued set.
The field identity is asserted before conditioning on penetration; no biased
fresh-field law is assumed. from: P6.1, L6.3, U6.1c, U6.2a, U6.2c. -/
def U6_2b : Prop := ∀ᵐ J ∂auxiliaryLaw, ∀ W,
  Occurs (walls false J) W → ∀ s : Side,
    (∃ P t, EnclosingParent (walls true J) (W.side s) P t) ∧
    ∀ P t, EnclosingParent (walls true J) (W.side s) P t →
      ∃ σ : ℝ, (σ = -1 ∨ σ = 1) ∧
        sideHeight (actualLevel (liftAtWall J W) P) t = W.datum s + σ * heightGap ∧
        (closure (W.side s) ∩ (sideCarpet (walls true J) P t ∪ W.loop.trace)) \ {pole} =
          pt '' (asymmetricLayer (sideWindow W s) (baseMean W s) σ (baseField J W s)).trace

/-- D6.6 label and fresh-kernel obligations, pp. 95–96.
from: U6.2a, L6.5; X-ASW-BTLS. -/
def D6_6_kernel : Prop := ∀ U : Window, IsJordanWindow U → ∀ c : ℝ,
  (∀ n, SweepFresh U c n) ∧
  ∀ᵐ h ∂gffLaw U (fun _ => c * heightGap),
    (∀ a i, (sweepNode U c h (a ++ [i])).present = true →
      (sweepNode U c h (a ++ [i])).mean = (sweepNode U c h a).mean - 1 ∨
      (sweepNode U c h (a ++ [i])).mean = (sweepNode U c h a).mean + 1) ∧
    (∀ a, IsTerminal U c h a → ∃ n, CellIndex U (fullLayer U c h) n ∧
      (sweepNode U c h a).domain = cell U (fullLayer U c h) n) ∧
    ∀ a, Even a.length → (sweepNode U c h a).present = true →
      (sweepNode U c h a).active = true → (sweepNode U c h a).mean = c

/-- D6.6 geometric identification, pp. 95–96. Islands are actual E walls;
terminal second-step cells are the original O children and precisely the
children touched by the first fan. from: U6.2a, U6.2b, L6.5. -/
def D6_6_walls : Prop := ∀ᵐ J ∂auxiliaryLaw, ∀ W,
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
    ∀ V, DirectChild (walls false J) W s V →
      ((V.loop.trace ∩ pt '' (halfLayer N.domain N.mean N.field).trace).Nonempty ↔
        ∃ i j, IsTerminal U c h (a ++ [i,j]) ∧
          V.loop.trace = frontier (onSphere (sweepNode U c h (a ++ [i,j])).domain))

/-- D6.6, pp. 95–96. The canonical paired sweep's asserted identities are
theorems to prove, not fields built into its recursive definition.
from: D6_6_kernel, D6_6_walls. -/
def D6_6 : Prop := D6_6_kernel ∧ D6_6_walls

end CriticalFK.S10
