import CriticalFK.I01StatementsDiagonal
import CriticalFK.I01DefsSurface

/-! P1382: the repaired recoupling. `SameRawStages` asks that every finite stage keeps its joint law with ONE
limit sphere. Here every stage has its own copy of the sphere, and the copies converge to the limit. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P1382
open I01

/-- Stage j of y is stage r j of x, read with a copy of the sphere and the height which agrees from some j on with
the limit of y in every test of the countable family B. -/
def NearRawStages {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] (x : RawSurfaceData Ω)
    (y : RawSurfaceData Ω') (r : ℕ → ℕ) (B : ℕ → Set (S09.SphereMarked × ℝ)) : Prop :=
  y.primary.scale = x.primary.scale ∘ r ∧ ∃ s : ℕ → Ω' → RawStage,
    (∀ j, Measurable (rawStage x (r j)) ∧ Measurable (s j) ∧
      y.primary.law.map (s j) = x.primary.law.map (rawStage x (r j))) ∧
    ∀ᵐ ω ∂y.primary.law,
      (∀ j, (s j ω).1 = y.primary.finite j ω ∧ (s j ω).2.1 = (rawStage y j ω).2.1) ∧
      ∀ c, ∀ᶠ j in atTop, ((s j ω).2.2 ∈ B c ↔ (y.sphere ω,y.height ω) ∈ B c)

/-- Repaired text of `P703.Gap1`. -/
def UnitRecoupling : Prop :=
  ∀ (n : ℕ → ℕ) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsUnitChartExtraction n x →
    ∀ B : ℕ → Set (S09.SphereMarked × ℝ), (∀ c, MeasurableSet (B c)) →
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (y : RawSurfaceData Ω') (r : ℕ → ℕ),
      StrictMono r ∧ IsUnitChartExtraction (n ∘ r) y ∧ NearRawStages x y r B ∧
      HasRawELLimits y (fun _ => 1)

/-- The same repair of `I01.RawDecoratedRecoupling`. -/
def FreeRecoupling : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω),
    IsRawChartExtraction x → ∀ unit : ℕ → ℝ, (∀ j, 0 < unit j) →
    ∀ B : ℕ → Set (S09.SphereMarked × ℝ), (∀ c, MeasurableSet (B c)) →
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (y : RawSurfaceData Ω') (r : ℕ → ℕ),
      StrictMono r ∧ IsRawChartExtraction y ∧ NearRawStages x y r B ∧
      HasRawELLimits y (unit ∘ r) ∧ inputLaw y = inputLaw x

end CriticalFK.P1382
