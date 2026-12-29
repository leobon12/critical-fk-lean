import CriticalFK.P705Paint

/-! The recolouring in `I01.surfaceLaw` is a Borel function of the embedded input and the plain sample (lemmas of P704, moved
down). So `surfaceLaw` is a probability measure whose first marginal is the law of the surface. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P589.Colours
open I01

theorem colouredSample_measurable (g : ReadChart) :
    Measurable fun p : SurfaceInput × S10.WallSample => colouredSample g p.1 p.2 :=
  (paintSample_measurable g).comp (f := fun p : SurfaceInput × S10.WallSample => (p.1.2.1.1,p.2)) (by fun_prop)

end CriticalFK.P589.Colours

namespace CriticalFK.P589
open I01

/-- The map which gives the auxiliary field the colours of the map. -/
def recolour {Ω : Type} [MeasurableSpace Ω] (g : ReadChart) (x : RawSurfaceData Ω) (s : Ω × S10.WallSample) :
    Ω × S10.WallSample := (s.1,colouredSample g (surfaceInput x s.1) s.2)

theorem surfaceLaw_eq_map {Ω : Type} [MeasurableSpace Ω] (g : ReadChart) (x : RawSurfaceData Ω) :
    surfaceLaw g x = (plainSurfaceLaw g x).map (recolour g x) := rfl

theorem recolour_aemeasurable {Ω : Type} [MeasurableSpace Ω] {κ : SurfaceKind} {x : RawSurfaceData Ω} (hx : IsSurface κ x)
    (g : ReadChart) {μ : Measure (Ω × S10.WallSample)} (hμ : μ.map Prod.fst = x.primary.law) :
    AEMeasurable (recolour g x) μ := by
  have q : Measure.QuasiMeasurePreserving Prod.fst μ x.primary.law := ⟨measurable_fst, hμ.le.absolutelyContinuous⟩
  have h : AEMeasurable (fun s : Ω × S10.WallSample => (surfaceInput x s.1,s.2)) μ :=
    ((SurfaceInputMeasurable_of κ Ω x hx).2.comp_quasiMeasurePreserving q).prodMk measurable_snd.aemeasurable
  have h1 : AEMeasurable (Prod.fst : Ω × S10.WallSample → Ω) μ := measurable_fst.aemeasurable
  exact h1.prodMk ((Colours.colouredSample_measurable g).comp_aemeasurable
    (f := fun s : Ω × S10.WallSample => (surfaceInput x s.1,s.2)) h)

theorem surfaceLaw_properties
    (hf : I01.FieldCompanionExtension)
    (hg : ∀ g, Measurable (gaugeTarget g))
    {Ω : Type} [MeasurableSpace Ω] (κ : SurfaceKind)
    (x : RawSurfaceData Ω) (hx : IsSurface κ x) (g : ReadChart) :
    IsProbabilityMeasure (surfaceLaw g x) ∧
      (surfaceLaw g x).map Prod.fst = x.primary.law := by
  obtain ⟨hp, hm⟩ := plainSurfaceLaw_properties hf hg κ x hx g
  have hr := recolour_aemeasurable hx g hm
  refine ⟨(Measure.isProbabilityMeasure_map_iff hr).2 hp, ?_⟩
  exact (AEMeasurable.map_map_of_aemeasurable (g := Prod.fst) measurable_fst.aemeasurable hr).trans hm

end CriticalFK.P589
