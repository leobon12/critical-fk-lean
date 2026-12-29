import CriticalFK.P704Plan
import CriticalFK.P1637Bare

/-! P1833: `P704.Gap8`, the surface with fresh area marks. Nothing in `I01.IsSharedInput` says that the marks of the embedded input are
free area marks, but `κ.Shared y` for the surface with fresh marks needs it. Here: the missing clause
`FreeMarks`, the repaired text, and the way back to the old name. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P1833
open I01

/-! `withMarks`, `FreeMarks`: `I01DefsSurface` (third clause of `I01.IsSharedInput`, and for exact sizes part of the last clause of `I01.IsUnitChartExtraction`). -/

/-- The clause for both kinds of surfaces. For exact sizes it is a projection of the extraction. -/
def KindFree {Ω : Type} [MeasurableSpace Ω] (_ : SurfaceKind) (x : RawSurfaceData Ω) : Prop := FreeMarks (inputLaw x)

/-- **The repaired text of `P704.Gap8`**: one hypothesis more, `KindFree κ x`. -/
def Gap8_repaired : Prop :=
  ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω) (T : CostUnits),
    IsSurface κ x → κ.Shared x → KindFree κ x → T.Positive → HasSurfaceLimits x T →
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (y : RawSurfaceData Ω') (X : Ω' → SurfaceInput), P704.IsFresh x T y X

/-- As soon as `IsSharedInput` has the clause, the old text follows. -/
theorem Gap8_of_clause (h : Gap8_repaired) (hs : ∀ Λ : Measure SurfaceInput, IsSharedInput Λ → FreeMarks Λ) : P704.Gap8 := by
  intro κ Ω _ x T hx hsh hT hl
  refine h κ Ω x T hx hsh ?_ hT hl
  cases κ with
  | free => exact hs _ hsh
  | unit n => exact P589.unit_free_marks hx

end CriticalFK.P1833
