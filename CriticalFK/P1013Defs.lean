import CriticalFK.P801RecoveryDefs

/-! Interfaces separating fixed-side analysis, geometric identification and
finite-record transport for P801.Gap10. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1013
open S10 P801

/-- The two additional geometric clauses in a spherical hierarchy. -/
def TreeRegular (D : JordanHierarchy) : Prop :=
  (∀ a, D.tree.active a →
    volume (pt ⁻¹' (D.tree.domain a \
      ⋃ i, ⋃ (_ : D.tree.active (i :: a)), D.tree.domain (i :: a))) = 0) ∧
  ∀ a, D.tree.active a → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
    Set.Infinite {i : ℕ | D.tree.active (i :: a) ∧
      D.height (i :: a) = D.height a + σ * (2 * heightGap)}

/-- A canonical spherical realization with its actual root, including the
coordinate pole when it belongs to that side. -/
def CanonicalSide (x : PalmSample) (L : PalmSample → PlaneField)
    (s : Side) (D : JordanHierarchy) : Prop :=
  D.tree.domain [] = x.2.side s ∧
  RealizesHierarchy (diskHierarchy (sideWindow x.2 s) (x.2.datum s)
    (restrictField (sideWindow x.2 s) (L x))) D

/-- The stronger Palm tree statement from which the unnormalized sample
geometry will be proved, rather than assigned as a separate gap. -/
def RegularPalmTrees (Q : Measure WallSample) (L : PalmSample → PlaneField) : Prop :=
  ∀ᵐ x ∂wallCampbell Q, ∀ s, ∃ D : JordanHierarchy,
    SideTree (L x) x.1.2 x.2 s D ∧
    RealizesHierarchy (diskHierarchy (sideWindow x.2 s) (x.2.datum s)
      (restrictField (sideWindow x.2 s) (L x))) D ∧ TreeRegular D

/-- Finite windows for disintegration are sets of walls, as required by
SidePalmPrescription; they do not select a later field observation. -/
def wallWindow (Q : Measure WallSample) (B : Set S10.Wall) : Measure PalmSample :=
  (wallCampbell Q).restrict (Prod.snd ⁻¹' B)

/-- Conditional on the marked wall, the two restrictions have their joint
product law. The ambient real field kernel retains distributions crossing
the wall. Its values need not be specified at exceptional walls. -/
def JointSideLaws (Q : Measure WallSample) (L : PalmSample → PlaneField) : Prop :=
  ∀ B : Set S10.Wall, MeasurableSet B → wallCampbell Q (Prod.snd ⁻¹' B) < ∞ →
    ∃ K : Kernel S10.Wall PlaneField, IsMarkovKernel K ∧
      ((wallWindow Q B).map Prod.snd).compProd K =
        (wallWindow Q B).map (fun x => (x.2, L x)) ∧
      ∀ᵐ W ∂(wallWindow Q B).map Prod.snd,
        W.Valid ∧ pole ∉ W.loop.trace ∧
        (K W).map (fun h => (restrictField (sideWindow W .left) h,
          restrictField (sideWindow W .right) h)) =
          (gffLaw (sideWindow W .left) (fun _ => W.datum .left)).prod
            (gffLaw (sideWindow W .right) (fun _ => W.datum .right))

/-- All earlier layers, including their complete labels. This is deliberately
larger than the sigma algebra of the last filled layer alone. -/
def generationPast (U : Window) (c : ℝ) (n : ℕ) : MeasurableSpace (Fld U) :=
  ⨆ m : {m : ℕ // m ≤ n}, MeasurableSpace.comap
    (P203.generationLayer U c m) inferInstance

/-- Full characters on a fixed Dirichlet domain, including exterior sides.
No test is required to vanish on any revealed carpet. -/
def FixedFresh : Prop :=
  ∀ (U : Window), IsDirichletDomain U → ∀ (c : ℝ) (n : ℕ) (E : Set (Fld U)),
    MeasurableSet[generationPast U c n] E → ∀ φ : Test U,
      (∫ h in E, cis (h φ) ∂gffLaw U (fun _ => c)) =
        ∫ h in E,
          let A := P203.generationLayer U c n h
          charGaussian (∫ z, layerMean U A z * φ z)
            (greenCov (points U \ A.trace) φ φ) ∂gffLaw U (fun _ => c)

end CriticalFK.P1013
