import CriticalFK.I01DefsSharedInput
import CriticalFK.I01DefsActualUnits

/-! The hypothesis `IsSharedInput` for both kinds of surfaces. -/
noncomputable section
open MeasureTheory
namespace CriticalFK.I01

/-- Maps of random size: the input law is the shared one. Maps with exactly n edges: nothing is asked. -/
def SurfaceKind.Shared {Ω : Type} [MeasurableSpace Ω] : SurfaceKind → RawSurfaceData Ω → Prop
  | .free, x => IsSharedInput (inputLaw x)
  | .unit _, _ => True

theorem SurfaceKind.shared_free {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω}
    (h : IsSharedInput (inputLaw x)) : SurfaceKind.Shared .free x := h

theorem SurfaceKind.shared_unit {Ω : Type} [MeasurableSpace Ω] (n : ℕ → ℕ) (x : RawSurfaceData Ω) :
    SurfaceKind.Shared (.unit n) x := trivial

/-- A subsequence has the same input. -/
theorem inputLaw_restrict {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) (r : ℕ → ℕ) :
    inputLaw (x.restrict r) = inputLaw x := rfl

theorem SurfaceKind.Shared.restrict {Ω : Type} [MeasurableSpace Ω] {κ : SurfaceKind} {x : RawSurfaceData Ω}
    (h : κ.Shared x) (r : ℕ → ℕ) : (κ.restrict r).Shared (x.restrict r) := by
  cases κ with
  | free => exact h
  | unit n => trivial

theorem SurfaceKind.Shared.congr {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {κ : SurfaceKind}
    {x : RawSurfaceData Ω} {y : RawSurfaceData Ω'} (h : κ.Shared x) (e : inputLaw y = inputLaw x) : κ.Shared y := by
  cases κ with
  | free => exact show IsSharedInput _ from e ▸ h
  | unit n => trivial

end CriticalFK.I01
