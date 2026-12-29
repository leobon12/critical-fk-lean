import CriticalFK.S49Statements4
import CriticalFK.S49Statements1
import CriticalFK.P189Borel
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! P621: recovering a marked disk from its field and second boundary label. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P621
open S49

local instance : StandardBorelSpace S04.StripField := LQGMetric.standardBorelSpace_distOn _
local instance : StandardBorelSpace PField := LQGMetric.standardBorelSpace_distOn _
local instance : StandardBorelSpace (FiniteMeasure ℂ) := P189.finite_standard

def diskCode (d : S04.DiskState × ℂ) : ℝ × PField :=
  (S04.lengthTurn (circleLen 2 (discOf 2 d)) 1 (farEnd d.2), discOf 2 d)

/-- The full Borel set on which the canonical strip chart is recoverable. -/
structure DiskChart where
  carrier : Set (S04.DiskState × ℂ)
  measurableSet_carrier : MeasurableSet carrier
  nonempty_carrier : carrier.Nonempty
  measurable_code : Measurable fun d : carrier => diskCode d.1
  injective_code : InjOn diskCode carrier
  full : ∀ l : ℝ, 0 < l → ∀ᵐ d ∂markedDisk 2 l, d ∈ carrier
  correct : ∀ d ∈ carrier, ‖d.2‖ < 1 ∧
    rootMap d.2 (label 2 (diskCode d).2 (diskCode d).1) = 1

theorem DiskChart.inverse (c : DiskChart) :
    ∃ T : ℝ × PField → S04.DiskState × ℂ, Measurable T ∧
      ∀ d ∈ c.carrier, T (diskCode d) = d := by
  let : Nonempty c.carrier := c.nonempty_carrier.to_subtype
  let : StandardBorelSpace c.carrier := c.measurableSet_carrier.standardBorel
  have hi : Function.Injective (fun d : c.carrier => diskCode d.1) := by
    intro x y h
    exact Subtype.ext (c.injective_code x.2 y.2 h)
  let e := c.measurable_code.measurableEmbedding hi
  refine ⟨fun x => (e.invFun x).1, measurable_subtype_coe.comp e.measurable_invFun, ?_⟩
  intro d hd
  exact congrArg Subtype.val (e.leftInverse_invFun ⟨d, hd⟩)

theorem DiskChart.measurableSet_image (c : DiskChart) :
    MeasurableSet (diskCode '' c.carrier) := by
  let : StandardBorelSpace c.carrier := c.measurableSet_carrier.standardBorel
  have hi : Function.Injective (fun d : c.carrier => diskCode d.1) := by
    intro x y h
    exact Subtype.ext (c.injective_code x.2 y.2 h)
  convert (c.measurable_code.measurableEmbedding hi).measurableSet_range using 1
  exact Set.image_eq_range _ _

theorem disk_of_chart (c : DiskChart)
    (hc : ∀ l : ℝ, 0 < l → AEMeasurable diskCode (markedDisk 2 l) ∧
      (markedDisk 2 l).map diskCode = S08.phaseLaw.prod (discLaw 2 l)) : E5_disk := by
  obtain ⟨T, hT, hleft⟩ := c.inverse
  refine ⟨T, hT, fun l hl => ?_⟩
  obtain ⟨hm, he⟩ := hc l hl
  have hleft_ae : (T ∘ diskCode) =ᵐ[markedDisk 2 l] id :=
    (c.full l hl).mono fun d hd => hleft d hd
  constructor
  · change (S08.phaseLaw.prod (discLaw 2 l)).map T = _
    rw [← he, AEMeasurable.map_map_of_aemeasurable hT.aemeasurable hm,
      Measure.map_congr hleft_ae, Measure.map_id]
  · change ∀ᵐ x ∂S08.phaseLaw.prod (discLaw 2 l), _
    rw [← he]
    have hs : ∀ᵐ x ∂(markedDisk 2 l).map diskCode, x ∈ diskCode '' c.carrier :=
      (ae_map_iff hm c.measurableSet_image).2
        ((c.full l hl).mono fun d hd => ⟨d, hd, rfl⟩)
    filter_upwards [hs] with x hx
    obtain ⟨d, hd, rfl⟩ := hx
    rw [hleft d hd]
    exact ⟨rfl, c.correct d hd⟩

#print axioms disk_of_chart
end CriticalFK.P621
