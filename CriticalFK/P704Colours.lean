import CriticalFK.P704Repair
import CriticalFK.P704Reduce
import CriticalFK.P589Colours

/-! P704. The auxiliary field with the colours of the map is drawn from the embedded input (`P705.paintedKernel`; the
measurability stands in `P705Paint`). So it tells nothing about the profiles beyond the embedded input (`noNews`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P704
open I01

theorem component_measurable {X : Type*} [MeasurableSpace X] {L : X → ST3.Loop} {p q : X → ST1.Sphere}
    (hL : Measurable L) (hp : Measurable p) (hq : Measurable q) :
    MeasurableSet {x | q x ∈ connectedComponentIn (L x).traceᶜ (p x)} := P589.Colours.component_measurable hL hp hq

theorem rootArea_measurable : Measurable rootArea := by
  have h : Measurable (Sum.elim (fun _ => 0) (fun n => n.2.2.2.2.2.1) : Unit ⊕ S12.PrimaryNode → ℝ≥0∞) :=
    Measurable.sumElim measurable_const (by fun_prop)
  exact (h.comp ((measurable_pi_apply []).comp measurable_fst)).ennreal_toReal

section Facts
variable (hf : FieldInputMeasurable) {Ω : Type} [MeasurableSpace Ω] {κ : SurfaceKind} {x : RawSurfaceData Ω}
  (hx : IsSurface κ x) {g : ReadChart} (hg : g ≠ .finite)
include hf hx hg

theorem fst_surfaceLaw' : (surfaceLaw' g x).map Prod.fst = x.primary.law := (hf κ Ω x hx g hg).2.1

theorem fieldInput_aemeasurable' : AEMeasurable (fieldInput x) (surfaceLaw' g x) := (hf κ Ω x hx g hg).2.2.1

/-- The coloured field tells nothing about the profiles beyond the embedded input. -/
theorem noNews [IsFiniteMeasure x.primary.law] [IsFiniteMeasure (surfaceLaw' g x)] {Z : Type} [MeasurableSpace Z]
    [StandardBorelSpace Z] [Nonempty Z] {z : Ω → Z} (hz : Measurable z) :
    ∀ᵐ s ∂surfaceLaw' g x, condDistrib (fun s : Ω × S10.WallSample => z s.1) (fieldInput x) (surfaceLaw' g x)
      (fieldInput x s) = condDistrib z (surfaceInput x) x.primary.law (surfaceInput x s.1) :=
  given_fieldInput hf hx hg hz

end Facts

end CriticalFK.P704
