import CriticalFK.I01StatementsActual8
import CriticalFK.I01StatementsActualFamilies

/-! P545: the two pieces of `I01.L8_8_ordinary_actual` which no named statement contains. Comments: `P545Plan.lean`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P545
open I01

/-- Two copies of the fields which agree on U, with a whole wall around K in U: inputs over them can be coupled so that
the kernels of the tests in K agree. -/
def SharedWall : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (y : RawSurfaceData Ω) (T : CostUnits),
    IsSurface .free y → T.Positive → HasSurfaceLimits y T →
    ∀ (K : Set ℂ) (U : Window), IsCompact K →
    ∀ P : Measure ((PlaneField × S10.AuxiliaryField) × (PlaneField × S10.AuxiliaryField)), IsProbabilityMeasure P →
      P.map Prod.fst ≪ (fieldInputLaw .marks y).map (inputFields .marks) →
      P.map Prod.snd ≪ (fieldInputLaw .marks y).map (inputFields .marks) →
      (∀ᵐ p ∂P, S16.localFields U p.1 = S16.localFields U p.2 ∧
        ∃ wall side, S16.WholeWallAround p.1 K U wall side) →
      ∃ Q : Measure (FieldInput × FieldInput),
        Q.map (fun q => (inputFields .marks q.1,inputFields .marks q.2)) = P ∧
        Q.map Prod.fst ≪ fieldInputLaw .marks y ∧ Q.map Prod.snd ≪ fieldInputLaw .marks y ∧
        ∀ᵐ q ∂Q, ∀ a, (profileExperiment .marks y T K U).fullKernel a q.1 =
          (profileExperiment .marks y T K U).fullKernel a q.2

/-- A smooth change with compact support keeps the null sets of the field of the sphere with its marks at 0, 1, ∞. -/
def SmoothClass : Prop :=
  ∀ f : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
    let real : Measure PlaneField := ((ST2.Pcrit : Measure ST2.State).prod (gaussianReal 0 1)).map
      fun p => shift (ST2.localField 2 p.1.1) p.2
    real.map (fun h => h + regular ⊤ f) ≪ real

end CriticalFK.P545
