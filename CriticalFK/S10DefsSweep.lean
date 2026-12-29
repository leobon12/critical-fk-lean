import CriticalFK.S10DefsFans
import CriticalFK.S10DefsPalm

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.S10

def completedHalfLayers (U : Window) (c : ℝ) (h : Fld U) (n : ℕ) : Set ℂ :=
  closure (drawnHalfLayers U c h n ∪ ⋃ a : List ℕ, ⋃ (_ : a.length = n),
    ⋃ (_ : (sweepNode U c h a).present = true ∧ (sweepNode U c h a).active = true),
      (fullLayer (sweepNode U c h a).domain (sweepNode U c h a).mean
        (sweepNode U c h a).field).trace)

def asymmetricLayer (U : Window) (c t : ℝ) : Fld U → Layer :=
  twoValued U (c * heightGap) ((2 - t) * heightGap) ((2 + t) * heightGap)

def FlankMonotone (p : Curve) (f : SphereMap) : Prop :=
  let q := p.map (InverseOn f (closure half))
  ∀ s : Side, ∀ t u : ℝ, 0 ≤ t → t ≤ u → u < 1 →
    q.run t ∈ s.physicalRay → q.run u ∈ s.physicalRay →
      |(value (q.run t)).re| ≤ |(value (q.run u)).re|

def TargetSeparation (U : Window) (p q : Curve) : Prop :=
  ∃ a : Curve, a.Prefix p ∧ a.Prefix q ∧
    ∃ V W : Region, IsComp (onSphere U \ a.trace) V ∧
      IsComp (onSphere U \ a.trace) W ∧ V ≠ W ∧
      (p.after a).trace ⊆ closure V ∧ (q.after a).trace ⊆ closure W

def DenseBoundaryCrosscuts (U : Window) (p : ℕ → Curve) : Prop :=
  ∀ z ∈ frontier (onSphere U), ∀ ε > 0,
    ∃ a ∈ fanExcursions U p, a.trace ⊆ sBall z ε

def EnclosingParent (S : WallSystem) (D : Region) (P : Wall) (s : Side) : Prop :=
  Occurs S P ∧ closure D ⊆ closure (P.side s) ∧
    ¬ ∃ V t, DirectChild S P s V ∧ D ⊆ V.side t ∧ V.side t ⊆ P.side s

def baseMean (W : Wall) (s : Side) : ℝ := W.datum s / heightGap
def baseField (J : AuxiliaryField) (W : Wall) (s : Side) : Fld (sideWindow W s) :=
  restrictField (sideWindow W s) (liftAtWall J W)

def ReturnContainment (U : Window) (c : ℝ) (h : Fld U) : Prop :=
  ∀ a : List ℕ, Even a.length → (sweepNode U c h a).present = true →
    (sweepNode U c h a).active = true → ∀ i j : ℕ,
      (sweepNode U c h (a ++ [i,j])).present = true →
      (sweepNode U c h (a ++ [i,j])).mean = c →
        closure (points (sweepNode U c h (a ++ [i,j])).domain) ⊆
          points (sweepNode U c h a).domain

def ReachesOriginalChildren (U : Window) (c : ℝ) (h : Fld U) : Prop :=
  ∀ n, CellIndex U (fullLayer U c h) n → ∃ a : List ℕ,
    IsTerminal U c h a ∧
      (sweepNode U c h a).domain = cell U (fullLayer U c h) n

example (U : Window) (c : ℝ) (h : Fld U) :
    asymmetricLayer U c 1 h = twoValued U (c * heightGap) heightGap (3 * heightGap) h := by
  norm_num [asymmetricLayer]

end CriticalFK.S10
