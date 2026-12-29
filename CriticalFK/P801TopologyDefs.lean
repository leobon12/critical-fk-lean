import CriticalFK.P801LocalDefs
import CriticalFK.P203Preliminary
import CriticalFK.S10StatementsWalls
import CriticalFK.P208Labels

/-! Deterministic interfaces. All heights below are in ONE real field.
The geometry on the sphere does not remove the coordinate pole. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P801
open S10

def realSideMean (h : PlaneField) (W : S10.Wall) (s : Side) : ℝ :=
  sideHeight (actualLevel h W) s

/-- Geometric realization of all strict descendants on one side of a wall.
The reverse clause rules out extra walls omitted by the address map. -/
def SideTree (h : PlaneField) (S : WallSystem) (W : S10.Wall) (s : Side)
    (D : JordanHierarchy) : Prop :=
  D.tree.domain [] = W.side s ∧ D.height [] = realSideMean h W s ∧
  (∀ a, a ≠ [] → D.tree.active a → ∃ V t,
    Occurs S V ∧ V.side t = D.tree.domain a ∧
      realSideMean h V t = D.height a) ∧
  ∀ V, Occurs S V → V.loop.trace ⊆ W.side s →
    ∃ a t, a ≠ [] ∧ D.tree.active a ∧ V.side t = D.tree.domain a

/-- Purely samplewise geometry, without any conditional probability claim.
Null carpets are tested in the plane chart; singleton poles have zero area. -/
def SphericalHierarchy (h : PlaneField) (S : WallSystem) : Prop :=
  (∀ W, Occurs S W → IsActualLevel h W (actualLevel h W)) ∧
  ∀ W, Occurs S W → ∀ s, ∃ D : JordanHierarchy, SideTree h S W s D ∧
    (∀ a, D.tree.active a →
      volume (pt ⁻¹' (D.tree.domain a \
        ⋃ i, ⋃ (_ : D.tree.active (i :: a)), D.tree.domain (i :: a))) = 0) ∧
    ∀ a, D.tree.active a → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      Set.Infinite {i : ℕ | D.tree.active (i :: a) ∧
        D.height (i :: a) = D.height a + σ * (2 * heightGap)}

/-- Before rerooting, only the sides avoiding the chosen pole have a
Gibbs tree. Requiring BOTH sides here would make inversion circular. -/
def RootedSphereHierarchy (root : ST3.Sphere) (h : PlaneField)
    (S : WallSystem) : Prop :=
  (∀ W, Occurs S W → IsActualLevel h W (actualLevel h W)) ∧
  ∀ W, Occurs S W → ∀ s, root ∉ W.side s →
    ∃ D : JordanHierarchy, SideTree h S W s D ∧
      (∀ a, D.tree.active a →
        volume (pt ⁻¹' (D.tree.domain a \
          ⋃ i, ⋃ (_ : D.tree.active (i :: a)), D.tree.domain (i :: a))) = 0) ∧
      ∀ a, D.tree.active a → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
        Set.Infinite {i : ℕ | D.tree.active (i :: a) ∧
          D.height (i :: a) = D.height a + σ * (2 * heightGap)}

/-- STAR, open-arc exclusion, and height rigidity for sides wholly in O.
An integer shift aligns the second real lift throughout O. -/
structure CellComparison (O : Region) (h k : PlaneField)
    (S T : WallSystem) (d : ℝ) : Prop where
  star : ∀ W V s t, Occurs S W → Occurs T V →
    W.side s ⊆ O → V.side t ⊆ O → W.side s ⊆ V.side t →
    2 * heightGap ≤ |realSideMean h W s - (realSideMean k V t - d)| →
      ∃ X u, DirectChild T V t X ∧ W.side s ⊆ X.side u ∧ X.side u ⊆ V.side t
  crosscut : ∀ W V s t, Occurs S W → Occurs T V →
    W.side s ⊆ O → V.side t ⊆ O →
    2 * heightGap ≤ |realSideMean h W s - (realSideMean k V t - d)| →
      ¬ ProperBoundaryComponent (W.side s) (V.side t)
  equal_height : ∀ W V s t, Occurs S W → Occurs T V →
    W.side s ⊆ O → V.side t ⊆ O → W.side s = V.side t →
      realSideMean h W s = realSideMean k V t - d

def RootedComparison (a b : ST3.Sphere) (h k : PlaneField)
    (S T : WallSystem) (d : ℝ) : Prop :=
  (∀ W V s t, Occurs S W → Occurs T V → a ∉ W.side s → b ∉ V.side t →
    W.side s ⊆ V.side t → 2 * heightGap ≤ |realSideMean h W s - (realSideMean k V t - d)| →
    ∃ X u, DirectChild T V t X ∧ W.side s ⊆ X.side u ∧ X.side u ⊆ V.side t) ∧
  (∀ W V s t, Occurs S W → Occurs T V → a ∉ W.side s → b ∉ V.side t →
    2 * heightGap ≤ |realSideMean h W s - (realSideMean k V t - d)| →
    ¬ ProperBoundaryComponent (W.side s) (V.side t)) ∧
  ∀ W V s t, Occurs S W → Occurs T V → a ∉ W.side s → b ∉ V.side t →
    W.side s = V.side t → realSideMean h W s = realSideMean k V t - d

/-- STAR for separating cells. `P` avoids `a` and contains `b`, `R` avoids `b` and contains `a`, and the
complement of `R` lies inside `P`. Then a direct child of `P` contains this complement; it may be equal to it
only when `P` and `R` are the same region between two walls, hence have the same real height. -/
def SeparatorComparison (a b : ST3.Sphere) (h k : PlaneField) (S T : WallSystem) (d : ℝ) : Prop :=
  ∀ P R t r, Occurs S P → Occurs T R → a ∉ P.side t → b ∈ P.side t → b ∉ R.side r → a ∈ R.side r →
    closure (R.side r.opp) ⊆ P.side t →
    ∃ X u, DirectChild S P t X ∧ X.side u ⊆ P.side t ∧
      (closure (R.side r.opp) ⊆ X.side u ∨
        R.side r.opp = X.side u ∧ realSideMean h P t = realSideMean k R r - d)

/-- Common cells at arbitrarily small scales on ONE countable dense set.
The dense set may be chosen off both carpets, but is not allowed to depend
on a subsequently tested arc. -/
def SmallCommonCells (O : Region) (S T : WallSystem) : Prop :=
  ∃ Z : Set ST3.Sphere, Z.Countable ∧ Dense Z ∧
    ∀ z ∈ Z ∩ O, ∀ ε > 0, ∃ W V s t, Occurs S W ∧ Occurs T V ∧
      W.side s = V.side t ∧ z ∈ W.side s ∧ W.side s ⊆ Metric.ball z ε ∩ O

def SameContainedWalls (O : Region) (S T : WallSystem) : Prop :=
  (∀ W, Occurs S W → W.loop.trace ⊆ O → ∃ V, Occurs T V ∧ SameWall W V) ∧
  ∀ V, Occurs T V → V.loop.trace ⊆ O → ∃ W, Occurs S W ∧ SameWall W V

/-- Local topology needed to recover an arc from accumulating descendants.
It includes the sphere-union alternative instead of a planar nesting rule. -/
def DescendantAgreement (O : Region) (S T : WallSystem) : Prop :=
  ∀ W s, Occurs S W → W.side s ⊆ O →
    ∀ V, Occurs S V → V.loop.trace ⊆ W.side s →
      ∃ X, Occurs T X ∧ SameWall V X

/-- Root-avoiding cells exhaust every compact set away from the root.
This excludes missing enclosing walls and maximal rooted forests. -/
def RootExhaustion (a : ST3.Sphere) (S : WallSystem) : Prop :=
  ∀ K : Set ST3.Sphere, IsCompact K → a ∉ K →
    ∃ W s, Occurs S W ∧ a ∉ W.side s ∧ K ⊆ W.side s

/-- Equality of the LOOPS: the marks need aligned fields (`P1021.sameSystem_of_actual_lifts`). -/
def RerootingTopology : Prop :=
  ∀ (p : Bool) (a b : ST3.Sphere) (h k : PlaneField) (S T : WallSystem) (j : ℤ),
    ValidSystem p S → ValidSystem p T → RootExhaustion a S → RootExhaustion b T →
    RootedSphereHierarchy a h S → RootedSphereHierarchy b k T →
    RootedComparison a b h k S T ((j : ℝ) * commonPeriod) →
    RootedComparison b a k h T S (-((j : ℝ) * commonPeriod)) →
    SeparatorComparison a b h k S T ((j : ℝ) * commonPeriod) →
    SeparatorComparison b a k h T S (-((j : ℝ) * commonPeriod)) →
    SmallCommonCells univ S T → P208.SameLoops S T

def FieldAlignedOn (O : Region) (h k : PlaneField) : Prop :=
  ∃ j : ℤ, restrictField (win (pt ⁻¹' O)) k =
    P38.fieldHeightEquiv (win (pt ⁻¹' O)) ((j : ℝ) * commonPeriod)
      (restrictField (win (pt ⁻¹' O)) h)

def ArcPropagation : Prop :=
  ∀ (p : Bool) (h k : PlaneField) (S T : WallSystem) (O : Region),
    IsOpen O → ValidSystem p S → ValidSystem p T →
    SphericalHierarchy h S → SphericalHierarchy k T →
    FieldAlignedOn O h k →
    DescendantAgreement O S T → DescendantAgreement O T S →
    SameContainedWalls O S T → SameLocalWalls O S T

/-- Opposite parity contact in a common real lift. This identifies the
physical real level, not merely its residue modulo the period. -/
def ContactTopology : Prop :=
  ∀ (h : PlaneField) (S T : WallSystem),
    ValidSystem false S → ValidSystem true T →
    SphericalHierarchy h S → SphericalHierarchy h T →
    CellComparison univ h h S T 0 → CellComparison univ h h T S 0 →
    (∀ W V, Occurs S W → Occurs T V → NoCrossing W V ∧
      ∀ s, TouchesFrom W V s → actualLevel h W = realSideMean h V s) ∧
    ∀ W V, Occurs T W → Occurs S V → NoCrossing W V ∧
      ∀ s, TouchesFrom W V s → actualLevel h W = realSideMean h V s

/-- A common-lift, samplewise hypothesis from which ContactTopology can
be applied to every counted pair. The shift formula is part of the data;
a residue equality cannot replace it. -/
def ContactSample (J : AuxiliaryField) (S T : WallSystem) : Prop :=
  ∃ h : PlaneField, IsRealLift J h ∧
    SphericalHierarchy h S ∧ SphericalHierarchy h T ∧
    CellComparison univ h h S T 0 ∧ CellComparison univ h h T S 0 ∧
    (∀ W V, Occurs S W → Occurs T V →
      actualLevel (liftAtWall J V) W - V.datum Side.left =
        actualLevel h W - realSideMean h V Side.left) ∧
    ∀ W V, Occurs T W → Occurs S V →
      actualLevel (liftAtWall J V) W - V.datum Side.left =
        actualLevel h W - realSideMean h V Side.left

def LocalSample (O : Region) (S T : WallSystem) : Prop :=
  ∃ h k : PlaneField, SphericalHierarchy h S ∧ SphericalHierarchy k T ∧
    FieldAlignedOn O h k ∧
    DescendantAgreement O S T ∧ DescendantAgreement O T S ∧
    SameContainedWalls O S T

end CriticalFK.P801
