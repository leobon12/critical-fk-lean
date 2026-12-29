import CriticalFK.P545Carry
import CriticalFK.P545Push

/-! P545: kernels given the two fields are the same for the ordinary experiment and for its surface. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P545
open I01

/-- The passage profiles (first cost unit) among all profiles of a surface. -/
def passOf (v : SurfaceProfiles) : PassageProfiles := (fun q => (v 0 q).1.1,fun q => (v 0 q).1.2)

theorem passOf_measurable : Measurable passOf := by unfold passOf; fun_prop

section
variable {Ω : Type} [MeasurableSpace Ω] {x : OrdinaryData Ω} {ξ : ℝ} {i : ℤ}

namespace Carrier

/-- The law of the surface with its field J. -/
def law (c : Carrier x ξ i) : Measure (c.Space × S10.WallSample) := surfaceLaw .marks c.surface

def input (c : Carrier x ξ i) : c.Space × S10.WallSample → FieldInput := fieldInput c.surface

def fields (c : Carrier x ξ i) (s : c.Space × S10.WallSample) : Fields := inputFields .marks (c.input s)

def profiles (c : Carrier x ξ i) (s : c.Space × S10.WallSample) : SurfaceProfiles :=
  surfaceProfiles .marks c.surface c.units s.1

theorem prob (c : Carrier x ξ i) (hi : FieldInputMeasurable) : IsProbabilityMeasure c.law :=
  (hi _ _ _ c.isSurface .marks (by decide)).1

theorem input_aem (c : Carrier x ξ i) (hi : FieldInputMeasurable) : AEMeasurable c.input c.law :=
  (hi _ _ _ c.isSurface .marks (by decide)).2.2.1

theorem fields_aem (c : Carrier x ξ i) (hi : FieldInputMeasurable) : AEMeasurable c.fields c.law :=
  (P589.inputFields_measurable P589.gaugeTarget_measurable _).comp_aemeasurable (c.input_aem hi)

theorem profiles_measurable (c : Carrier x ξ i) : Measurable c.profiles := (c.limits .marks).2.1.comp measurable_fst

/-- Fields and a reading of the profiles: ordinary law = density of the full input times surface law. -/
theorem pair_law (c : Carrier x ξ i) (hx : IsOrdinaryExtraction x) (hi : FieldInputMeasurable) {Y : Type}
    [MeasurableSpace Y] {G : PassageProfiles → Y} (hG : Measurable G) :
    (ordinaryFieldLaw x).map (fun ω => (ordinaryFields x ω,G (ordinaryProfiles x ξ i ω.1))) =
      ((c.law.map fun s => (c.input s,G (passOf (c.profiles s)))).withDensity
        fun q => c.density (inputTarget q.1).1).map (Prod.map (inputFields .marks) id) := by
  have hF : Measurable (inputFields .marks) := P589.inputFields_measurable P589.gaugeTarget_measurable _
  have hR : Measurable fun q : Triple => (tripleFields q.1,G q.2) :=
    (tripleFields_measurable.comp measurable_fst).prodMk (hG.comp measurable_snd)
  have hT : Measurable fun q : FieldInput × PassageProfiles => ((inputTarget q.1,q.2) : Triple) :=
    (inputTarget_measurable.comp measurable_fst).prodMk measurable_snd
  have hd : Measurable fun q : Triple => c.density q.1.1 := c.measurable.comp measurable_fst.fst
  have hO : Measurable fun ω : OrdinaryFieldSample Ω =>
      (((markedTarget (x.limit ω.1) (x.height ω.1),ω.2),ordinaryProfiles x ξ i ω.1) : Triple) :=
    ((markedTarget_measurable.comp ((hx.2.2.2.1.comp measurable_fst).prodMk
      (hx.2.2.2.2.1.comp measurable_fst))).prodMk measurable_snd).prodMk
        ((ordinaryProfiles_measurable hx ξ i).comp measurable_fst)
  have hP : AEMeasurable (fun s => (c.input s,passOf (c.profiles s))) c.law :=
    (c.input_aem hi).prodMk (passOf_measurable.comp c.profiles_measurable).aemeasurable
  have hI : Measurable fun q : FieldInput × PassageProfiles => (q.1,G q.2) :=
    measurable_fst.prodMk (hG.comp measurable_snd)
  have hd' : Measurable fun q : FieldInput × Y => c.density (inputTarget q.1).1 :=
    c.measurable.comp (inputTarget_measurable.comp measurable_fst).fst
  have e1 : (ordinaryFieldLaw x).map (fun ω => (ordinaryFields x ω,G (ordinaryProfiles x ξ i ω.1))) =
      ((ordinaryFieldLaw x).map fun ω => (((markedTarget (x.limit ω.1) (x.height ω.1),ω.2),
        ordinaryProfiles x ξ i ω.1) : Triple)).map fun q => (tripleFields q.1,G q.2) := by
    rw [Measure.map_map hR hO]
    congr 1
  have e2 : (surfaceLaw .marks c.surface).map (fun s => (((markedTarget (c.surface.sphere s.1) (c.surface.height s.1),s.2),
      surfacePassage .marks c.surface c.units s.1) : Triple)) =
      (c.law.map fun s => (c.input s,passOf (c.profiles s))).map fun q => ((inputTarget q.1,q.2) : Triple) := by
    rw [AEMeasurable.map_map_of_aemeasurable hT.aemeasurable hP]; rfl
  have e3 : c.law.map (fun s => (c.input s,G (passOf (c.profiles s)))) =
      (c.law.map fun s => (c.input s,passOf (c.profiles s))).map fun q => (q.1,G q.2) := by
    rw [AEMeasurable.map_map_of_aemeasurable hI.aemeasurable hP]; rfl
  rw [e1, c.law_eq, e2, map_withDensity_comp _ hT hd, Measure.map_map hR hT, e3, map_withDensity_comp _ hI hd',
    Measure.map_map (hF.prodMap measurable_id) hI]
  rfl

/-- The ordinary fields are typical fields of the surface. -/
theorem fields_ac (c : Carrier x ξ i) (hx : IsOrdinaryExtraction x) (hi : FieldInputMeasurable) :
    (ordinaryFieldLaw x).map (ordinaryFields x) ≪ c.law.map c.fields := by
  have hF : Measurable (inputFields .marks) := P589.inputFields_measurable P589.gaugeTarget_measurable _
  have h := c.pair_law hx hi (G := fun _ => ()) measurable_const
  have h1 := congrArg (Measure.map Prod.fst) h
  have h2 : Measurable fun ω : OrdinaryFieldSample Ω => (ordinaryFields x ω,()) :=
    (ordinaryFields_measurable hx).prodMk measurable_const
  rw [Measure.map_map measurable_fst h2, Measure.map_map measurable_fst (hF.prodMap measurable_id)] at h1
  have h3 : AEMeasurable (fun s => (c.input s,())) c.law := (c.input_aem hi).prodMk aemeasurable_const
  have h4 := (withDensity_absolutelyContinuous (c.law.map fun s => (c.input s,()))
    fun q => c.density (inputTarget q.1).1).map (measurable_fst.comp (hF.prodMap measurable_id))
  rw [← h1, AEMeasurable.map_map_of_aemeasurable (measurable_fst.comp (hF.prodMap measurable_id)).aemeasurable h3] at h4
  exact h4

/-- Kernels of a reading which are functions of the fields on the surface are the kernels of the ordinary maps. -/
theorem kernel_eq (c : Carrier x ξ i) (hx : IsOrdinaryExtraction x) (hi : FieldInputMeasurable)
    [IsFiniteMeasure c.law] [IsFiniteMeasure (ordinaryFieldLaw x)] {Y : Type} [MeasurableSpace Y]
    [StandardBorelSpace Y] [Nonempty Y] {G : PassageProfiles → Y} (hG : Measurable G)
    (hk : ∀ᵐ s ∂c.law, condDistrib (fun s => G (passOf (c.profiles s))) c.input c.law (c.input s) =
      condDistrib (fun s => G (passOf (c.profiles s))) c.fields c.law (c.fields s)) :
    condDistrib (fun ω : OrdinaryFieldSample Ω => G (ordinaryProfiles x ξ i ω.1)) (ordinaryFields x)
        (ordinaryFieldLaw x) =ᵐ[(ordinaryFieldLaw x).map (ordinaryFields x)]
      condDistrib (fun s => G (passOf (c.profiles s))) c.fields c.law :=
  P705.condDistrib_transfer (w := fun v => c.density (inputTarget v).1) (c.input_aem hi)
    (hG.comp (passOf_measurable.comp c.profiles_measurable)).aemeasurable
    (P589.inputFields_measurable P589.gaugeTarget_measurable _) (ordinaryFields_measurable hx).aemeasurable
    (hG.comp ((ordinaryProfiles_measurable hx ξ i).comp measurable_fst)).aemeasurable
    (c.measurable.comp inputTarget_measurable.fst) hk (c.pair_law hx hi hG)

end Carrier
end
end CriticalFK.P545
