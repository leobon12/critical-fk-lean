import CriticalFK.P545Field
import CriticalFK.P545Read
import CriticalFK.P705Transfer
import CriticalFK.P704Products
import CriticalFK.P565Fields
import CriticalFK.P589Profiles

/-! P545: the ordinary experiment with its field J is an actual surface with a density which the full input knows
(from `OrdinarySurfaceCompanion`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P545
open I01

/-- A surface which carries the ordinary maps at offset i: joint law of full target, J and passage profiles. -/
structure Carrier {Ω : Type} [MeasurableSpace Ω] (x : OrdinaryData Ω) (ξ : ℝ) (i : ℤ) where
  Space : Type
  [space : MeasurableSpace Space]
  surface : RawSurfaceData Space
  units : CostUnits
  density : MarkedTarget → ℝ≥0∞
  isSurface : IsSurface .free surface
  shared : IsSharedInput (inputLaw surface)
  positive : units.Positive
  limits : HasSurfaceLimits surface units
  measurable : Measurable density
  law_eq : (ordinaryFieldLaw x).map (fun ω => (((markedTarget (x.limit ω.1) (x.height ω.1),ω.2),
      ordinaryProfiles x ξ i ω.1) : Triple)) =
    ((surfaceLaw .marks surface).map fun s => (((markedTarget (surface.sphere s.1) (surface.height s.1),s.2),
      surfacePassage .marks surface units s.1) : Triple)).withDensity fun q => density q.1.1

attribute [instance] Carrier.space

theorem ordinary_triple {Ω : Type} [MeasurableSpace Ω] {x : OrdinaryData Ω} (hx : IsOrdinaryExtraction x)
    [IsMarkovKernel fieldCompanionKernel] (ξ : ℝ) (i : ℤ) :
    (ordinaryFieldLaw x).map (fun ω => (((markedTarget (x.limit ω.1) (x.height ω.1),ω.2),
      ordinaryProfiles x ξ i ω.1) : Triple)) =
    addField targetKernel (x.law.map fun ω => (markedTarget (x.limit ω) (x.height ω),ordinaryProfiles x ξ i ω)) := by
  have := hx.2.1
  have ht : Measurable fun ω => markedTarget (x.limit ω) (x.height ω) :=
    markedTarget_measurable.comp (hx.2.2.2.1.prodMk hx.2.2.2.2.1)
  rw [← addField_map targetKernel x.law ht (ordinaryProfiles_measurable hx ξ i)]
  rw [P705.ordinary_target_law hx]

theorem surface_triple {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} (hy : IsSurface .free y)
    [IsMarkovKernel fieldCompanionKernel] {T : CostUnits} (hl : HasSurfaceLimits y T) :
    (surfaceLaw .marks y).map (fun s => (((markedTarget (y.sphere s.1) (y.height s.1),s.2),
      surfacePassage .marks y T s.1) : Triple)) =
    addField targetKernel (y.primary.law.map fun ω => (markedTarget (y.sphere ω) (y.height ω),surfacePassage .marks y T ω)) := by
  have := (P589.surface_core _ _ hy).1
  have ht : Measurable fun ω => markedTarget (y.sphere ω) (y.height ω) :=
    markedTarget_measurable.comp (hy.1.2.1.prodMk hy.1.2.2.1)
  rw [← addField_map targetKernel y.primary.law ht (surfacePassage_measurable hl .marks)]
  rw [P705.surface_target_law hy]

theorem carrier_exists (hc : I01.OrdinarySurfaceCompanion) (hf : I01.FieldCompanionExtension) {Ω : Type}
    [MeasurableSpace Ω] {x : OrdinaryData Ω} (hx : IsOrdinaryExtraction x) (ξ : ℝ) (i : ℤ) :
    Nonempty (Carrier x ξ i) := by
  have : IsMarkovKernel fieldCompanionKernel := hf.1
  have := hx.2.1
  obtain ⟨Ω', _, y, r, w, -, hy, hw, h⟩ := hc (fun _ => Ω) (fun _ => x) ξ (fun _ => i) (fun _ => hx)
  obtain ⟨h1, h2, h3, -⟩ := hy 0
  have h4 := (h 0).2.2
  have := (P589.surface_core _ _ h1).1
  refine ⟨⟨Ω', y 0, ordinaryUnits x ξ i r, w, h1, (h 0).2.1, h2, h3, hw, ?_⟩⟩
  rw [ordinary_triple hx ξ i, surface_triple h1 h3, h4]
  refine addField_withDensity targetKernel _ hw ?_
  rw [← h4]
  infer_instance

end CriticalFK.P545
