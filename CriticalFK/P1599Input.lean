import CriticalFK.I01DefsSharedInput
import CriticalFK.P589Surface

/-! P1599: the input law of a recoupling. A recoupling reads tree, sphere, height and places from one sample π whose law is
the old one, so the law of the embedded input is the old one. -/
noncomputable section
open MeasureTheory
namespace CriticalFK.P1599
open I01

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']

theorem inputLaw_of_read {x : RawSurfaceData Ω} {y : RawSurfaceData Ω'} (hx : IsRawChartExtraction x) {π : Ω' → Ω}
    (hm : Measurable π) (hl : y.primary.law.map π = x.primary.law)
    (h : ∀ ω, y.primary.limit ω = x.primary.limit (π ω) ∧ y.sphere ω = x.sphere (π ω) ∧ y.height ω = x.height (π ω)) :
    inputLaw y = inputLaw x := by
  have e : surfaceInput y = surfaceInput x ∘ π := funext fun ω => by
    obtain ⟨h1,h2,h3⟩ := h ω
    have h4 : placedCells y ω = placedCells x (π ω) := by unfold placedCells primaryPlaces; rw [h1]
    simp only [surfaceInput,embeddedPart,Function.comp_apply,h1,h2,h3,h4]
  have hi : AEMeasurable (surfaceInput x) (y.primary.law.map π) := by
    rw [hl]; exact (P589.SurfaceInputMeasurable_of .free Ω x hx).2
  unfold inputLaw
  rw [e,← AEMeasurable.map_map_of_aemeasurable hi hm.aemeasurable,hl]

/-- The same for both kinds of surfaces. -/
theorem input_of_read {κ : SurfaceKind} {x : RawSurfaceData Ω} {y : RawSurfaceData Ω'} (hx : IsSurface κ x) {π : Ω' → Ω}
    (hm : Measurable π) (hl : y.primary.law.map π = x.primary.law)
    (h : ∀ ω, y.primary.limit ω = x.primary.limit (π ω) ∧ y.sphere ω = x.sphere (π ω) ∧ y.height ω = x.height (π ω)) :
    P589.KindClause κ (y.primary.law.map (surfaceInput y)) :=
  K15.explored_read (P589.SurfaceInputMeasurable_of κ Ω x hx).2 hm hl (K15.input_read h) (P589.surface_clause hx)

end CriticalFK.P1599
