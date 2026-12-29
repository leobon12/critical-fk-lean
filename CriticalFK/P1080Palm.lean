import CriticalFK.P1080Basic

/-! The single-root kernel interface needed before comparing two roots.
Its conditional records contain the marked wall, earlier layers, and the
exterior observations; none of these is replaced by a boundary germ. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1080
open S10 P801

/-- A probability-kernel version of PalmFresh at a fixed whole loop.
The record and all finite generations are exactly those of P801. -/
def FreshAtRoot (P : Measure PalmSample) (L : PalmSample → PlaneField)
    (W : S10.Wall) : Prop :=
  ∀ (s : Side) (n : ℕ) (E : Set PalmSample),
    MeasurableSet[palmPast L s n] E → ∀ φ : PlaneTest,
    tsupport φ ⊆ points (sideWindow W s) →
      (∫ x in E, cis (L x φ) ∂P) =
        ∫ x in E,
          let U := sideWindow W s
          let A := P203.generationLayer U (W.datum s) n (restrictField U (L x))
          charGaussian (∫ z, layerMean U A z * φ z)
            (greenCov (points U \ A.trace) φ φ) ∂P

/-- Disintegration on the whole marked wall, with one common kernel for
both sides and every earlier-layer/exterior record. Full disk laws occur
only after freezing this single root, never after freezing both roots. -/
def RootedPalmGibbs (Q : Measure WallSample) : Prop :=
  ∃ L : PalmSample → PlaneField, Measurable L ∧
  ∃ K : Kernel S10.Wall PalmSample, IsMarkovKernel K ∧
    (wallCampbell Q).map (fun x => (x.2, x)) =
      ((wallCampbell Q).map Prod.snd).compProd K ∧
    ∀ᵐ W ∂(wallCampbell Q).map Prod.snd,
      (∀ᵐ x ∂K W, x.2 = W ∧ L x = liftAtWall x.1.1 x.2 ∧
        ∀ s, ∃ D : JordanHierarchy,
          SideTree (L x) x.1.2 W s D ∧
          RealizesHierarchy (diskHierarchy (sideWindow W s) (W.datum s)
            (restrictField (sideWindow W s) (L x))) D) ∧
      (∀ s, HasFullGibbsLaw (K W) (sideWindow W s) (W.datum s)
        (fun x => restrictField (sideWindow W s) (L x))
        (fun x => diskHierarchy (sideWindow W s) (W.datum s)
          (restrictField (sideWindow W s) (L x)))) ∧
      FreshAtRoot (K W) L W

end CriticalFK.P1080
