import CriticalFK.I01StatementsActual8
import CriticalFK.I01StatementsActualFamilies
import CriticalFK.P704Core
import CriticalFK.P544Readouts
import CriticalFK.P705Target

/-! P545: target, fields and profiles of the ordinary experiment and of a surface are Borel readings. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P545
open I01

/-- Target, auxiliary field with its walls, profiles. -/
abbrev Triple := (MarkedTarget × S10.WallSample) × PassageProfiles

/-- The companion kernel with the colours, as a kernel on the full target. -/
abbrev targetKernel : Kernel MarkedTarget S10.WallSample := P705.targetKernel

abbrev Fields := PlaneField × S10.AuxiliaryField

/-- The two fields, from target and auxiliary field. -/
def tripleFields (v : MarkedTarget × S10.WallSample) : Fields := (shift (ST2.localField 2 v.1.1.1.1) v.1.2.2,v.2.1)

theorem tripleFields_measurable : Measurable tripleFields := by
  have h1 : Measurable fun v : MarkedTarget × S10.WallSample => ST2.localField 2 v.1.1.1.1 :=
    (P11.measurable_localField 2).comp (continuous_fst.measurable.comp measurable_fst.fst.fst)
  exact (Lib.N25_2.measurable_shiftMap.comp (h1.prodMk (by fun_prop))).prodMk (by fun_prop)

/-- The target, from the full input of a surface. -/
def inputTarget (v : FieldInput) : MarkedTarget × S10.WallSample := (markedTarget v.1.2.1.1 v.1.2.1.2,v.2)

theorem markedTarget_measurable : Measurable fun p : S09.SphereMarked × ℝ => markedTarget p.1 p.2 :=
  P705.markedTarget_measurable

theorem inputTarget_measurable : Measurable inputTarget :=
  (markedTarget_measurable.comp (by fun_prop : Measurable fun v : FieldInput => (v.1.2.1.1,v.1.2.1.2))).prodMk
    measurable_snd

theorem inputTarget_fields (v : FieldInput) : tripleFields (inputTarget v) = inputFields .marks v := rfl

theorem ordinary_fields {Ω : Type} [MeasurableSpace Ω] (x : OrdinaryData Ω) (ω : OrdinaryFieldSample Ω) :
    tripleFields (markedTarget (x.limit ω.1) (x.height ω.1),ω.2) = ordinaryFields x ω := by
  simp [tripleFields, markedTarget, gaugeTarget, ordinaryFields, OrdinaryData.field, OrdinaryData.state]

theorem ordinaryFields_measurable {Ω : Type} [MeasurableSpace Ω] {x : OrdinaryData Ω} (hx : IsOrdinaryExtraction x) :
    Measurable (ordinaryFields x) := by
  have h : ordinaryFields x = fun ω => tripleFields (markedTarget (x.limit ω.1) (x.height ω.1),ω.2) :=
    funext fun ω => (ordinary_fields x ω).symm
  rw [h]
  exact tripleFields_measurable.comp ((markedTarget_measurable.comp
    ((hx.2.2.2.1.comp measurable_fst).prodMk (hx.2.2.2.2.1.comp measurable_fst))).prodMk measurable_snd)

theorem ordinaryProfiles_measurable {Ω : Type} [MeasurableSpace Ω] {x : OrdinaryData Ω} (hx : IsOrdinaryExtraction x)
    (ξ : ℝ) (i : ℤ) : Measurable (ordinaryProfiles x ξ i) := by
  have h := hx.2.2.2.2.2.2.2.2.2.1 ξ i
  exact (Measurable.of_eval fun q => P544.measurable_lowerProfile _ h q).prodMk
    (Measurable.of_eval fun q => P544.measurable_upperProfile _ h q)

theorem surfacePassage_measurable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {T : CostUnits}
    (hl : HasSurfaceLimits y T) (g : ReadChart) : Measurable (surfacePassage g y T) := by
  have h : Measurable fun v : SurfaceProfiles => (((fun q => (v 0 q).1.1),fun q => (v 0 q).1.2) : PassageProfiles) := by
    fun_prop
  exact h.comp (hl g).2.1

end CriticalFK.P545
