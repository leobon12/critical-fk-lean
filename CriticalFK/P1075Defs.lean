import CriticalFK.P1013Base
import CriticalFK.P1013Defs
import CriticalFK.P209SideMeas

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1075
open S10 P1013

/-- The finite-window disintegration, before proving pole avoidance. -/
def SideKernels (Q : Measure WallSample) (L : PalmSample → PlaneField) : Prop :=
  ∀ B : Set S10.Wall, MeasurableSet B → wallCampbell Q (Prod.snd ⁻¹' B) < ∞ →
    ∃ K : Kernel S10.Wall PlaneField, IsMarkovKernel K ∧
      ((wallWindow Q B).map Prod.snd).compProd K =
        (wallWindow Q B).map (fun x => (x.2, L x)) ∧
      ∀ᵐ W ∂(wallWindow Q B).map Prod.snd,
        W.Valid ∧
        (K W).map (fun h => (restrictField (sideWindow W .left) h,
          restrictField (sideWindow W .right) h)) =
          (gffLaw (sideWindow W .left) (fun _ => W.datum .left)).prod
            (gffLaw (sideWindow W .right) (fun _ => W.datum .right))


end CriticalFK.P1075
