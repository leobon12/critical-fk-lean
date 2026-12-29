import CriticalFK.P705Joint
import CriticalFK.P519Versions

/-! P1415. All ordinary extractions have ONE limit law (state with its marks at 0, 1, ∞, loops, central loop,
height), by the common density of `I01.OrdinarySurfaceCompanion`. So the reference metric has the same law in all
of them (`P1415Cutoff`). -/
noncomputable section
open Set Filter MeasureTheory Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P1415
open I01

variable {Ω Ω₁ : Type} [MeasurableSpace Ω] [MeasurableSpace Ω₁]

/-- The normalized limit of an ordinary sample. -/
def target (x : OrdinaryData Ω) (ω : Ω) : MarkedTarget := markedTarget (x.limit ω) (x.height ω)

theorem target_measurable {x : OrdinaryData Ω} (hx : IsOrdinaryExtraction x) : Measurable (target x) :=
  P705.markedTarget_measurable.comp (hx.2.2.2.1.prodMk hx.2.2.2.2.1)

/-- The law of the normalized limit does not depend on the extraction. -/
theorem target_law_eq (hc : I01.OrdinarySurfaceCompanion) {x : OrdinaryData Ω} (hx : IsOrdinaryExtraction x)
    {x' : OrdinaryData Ω₁} (hx' : IsOrdinaryExtraction x') :
    x.law.map (target x) = x'.law.map (target x') := by
  let G : ℕ → Σ' (T : Type) (_ : MeasurableSpace T), {x : OrdinaryData T // IsOrdinaryExtraction x} :=
    fun e => if e = 0 then ⟨Ω, inferInstance, x, hx⟩ else ⟨Ω₁, inferInstance, x', hx'⟩
  let mF : ∀ e, MeasurableSpace (G e).1 := fun e => (G e).2.1
  let X : ∀ e, OrdinaryData (G e).1 := fun e => (G e).2.2.1
  have hX : ∀ e, IsOrdinaryExtraction (X e) := fun e => (G e).2.2.2
  obtain ⟨Ω', _, y, r, w, -, hy, hw, h⟩ := hc (fun e => (G e).1) X 1 (fun _ => 0) hX
  have key : ∀ e, (X e).law.map (target (X e)) = ((y 0).primary.law.map fun ω =>
      markedTarget ((y 0).sphere ω) ((y 0).height ω)).withDensity w := by
    intro e
    obtain ⟨hs, -, hl, hlaw, hin⟩ := hy e
    have hty : Measurable fun ω => markedTarget ((y e).sphere ω) ((y e).height ω) :=
      P705.markedTarget_measurable.comp (hs.1.2.1.prodMk hs.1.2.2.1)
    have hpy := P705.surfacePassage_measurable hl
    have hpx := P519.OrdinaryProfilesMeasurable_of _ (X e) (hX e) 1 0
    have h1 := congrArg (Measure.map Prod.fst) (h e).2.2
    have hmx : Measurable fun ω => (markedTarget ((X e).limit ω) ((X e).height ω),ordinaryProfiles (X e) 1 0 ω) :=
      (target_measurable (hX e)).prodMk hpx
    rw [Measure.map_map measurable_fst hmx] at h1
    refine (show (X e).law.map (target (X e)) = _ from h1).trans ?_
    refine (P705.withDensity_map_eq measurable_fst.aemeasurable hw).symm.trans ?_
    rw [Measure.map_map measurable_fst (hty.prodMk hpy)]
    refine congrArg (fun m => Measure.withDensity m w) ?_
    rw [← hlaw]
    refine Measure.map_congr ?_
    rw [hlaw]
    filter_upwards [hin] with ω hω
    exact congrArg (fun v : SurfaceInput => markedTarget v.2.1.1 v.2.1.2) hω
  exact (key 0).trans (key 1).symm

end CriticalFK.P1415
