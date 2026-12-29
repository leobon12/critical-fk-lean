import CriticalFK.P495Record
import CriticalFK.P495ChartOrientation
import CriticalFK.P495SideRoot

/-! P495: actual cut records provide positive global charts and full interior-loop correspondences. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P495
open S48 S09 S08 ST3

def recordSide (r : CutRecord) (side : Bool) : Bool := if side then !r.1.2.2.2 else r.1.2.2.2

theorem RecordGood.cut {r : CutRecord} (h : RecordGood r) (side : Bool) :
    InteriorCut 2 (forgetPalm r.1) (recordSide r side) (pairDisk (recordPair r) side) (r.2.2.1 side) := by
  obtain ⟨-, -, -, -, -, hf, ht, -⟩ := h.valid.1
  cases side
  · exact hf
  · exact ht

theorem RecordGood.chart_injective {r : CutRecord} (h : RecordGood r) (side : Bool) :
    Function.Injective (r.2.2.1 side) := by
  obtain ⟨-, -, -, -, -, -, -, hf, ht, -⟩ := h.valid.1
  cases side
  · exact hf
  · exact ht

theorem RecordGood.decoration {r : CutRecord} (h : RecordGood r) (side : Bool) :
    InteriorDecoration r.1.2.1 (r.2.2.2 side) (sideDomain r.1.2.2.1 (recordSide r side)) (r.2.2.1 side) := by
  cases side
  · exact h.valid.2.1
  · exact h.valid.2.2

theorem RecordGood.disk_loops {r : CutRecord} (h : RecordGood r) (side : Bool) :
    (∀ i : Occurrence (r.2.2.2 side), (occurrenceLoop i).IsSimple) ∧
    (∀ i : Occurrence (r.2.2.2 side), (occurrenceLoop i).trace ⊆ OnePoint.some '' Metric.ball (0 : ℂ) 1) :=
  ⟨(h.regular side).2.2.2.2.1.1, (h.regular side).2.2.2.2.2⟩

/-- Every actual chart has a positive extension; its trace correspondence is a correspondence of loops. -/
theorem record_chart {r : CutRecord} (h : RecordGood r) (side : Bool) :
    ∃ H : Sphere ≃ₜ Sphere,
      PositiveSphere H ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) 1, H (OnePoint.some z) = closureExtension (r.2.2.1 side) z) ∧
      H '' (OnePoint.some '' Metric.sphere (0 : ℂ) 1) = r.1.2.2.1.trace ∧
      H '' (OnePoint.some '' Metric.ball (0 : ℂ) 1) = sideDomain r.1.2.2.1 (recordSide r side) ∧
      ∃ b : Occurrence (r.2.2.2 side) ≃
          {i : Occurrence r.1.2.1 | (occurrenceLoop i).trace ⊆ sideDomain r.1.2.2.1 (recordSide r side)},
        ∀ i, occurrenceLoop (b i).val = (occurrenceLoop i).map H ∧
          intrinsicLength r.1.1 (occurrenceLoop (b i).val) =
            r.2.1.1.1 * cutLength (sideDisk (recordPair r) side 0).1.1 (occurrenceLoop i) := by
  obtain ⟨H, hp, he, hrim, hopen⟩ := InteriorCut_extension_positive
    (h.cut side) (h.chart_injective side) h.central_simple h.central_planar
  have htrace (i : Occurrence (r.2.2.2 side)) :
      OnePoint.infty ∉ (occurrenceLoop i).trace := by
    intro hi
    obtain ⟨z, -, hz⟩ := (h.disk_loops side).2 i hi
    exact OnePoint.coe_ne_infty z hz
  have hchart (i : Occurrence (r.2.2.2 side)) (z : ℂ)
      (hz : OnePoint.some z ∈ (occurrenceLoop i).trace) :
      H (OnePoint.some z) = closureExtension (r.2.2.1 side) z := by
    obtain ⟨w, hw, hwz⟩ := (h.disk_loops side).2 i hz
    have : w = z := OnePoint.coe_injective hwz
    subst w
    exact he z (Metric.ball_subset_closedBall hw)
  obtain ⟨b, hb⟩ := decoration_loops (h.decoration side) h.simple.1 (h.disk_loops side).1 htrace H hchart
  refine ⟨H, hp, he, hrim, hopen, b, fun i => ⟨hb i, h.agreement side i (b i).val ?_⟩⟩
  rw [hb i]
  exact trace_map_of_planar H (htrace i) (hchart i)

#print axioms record_chart
end CriticalFK.P495
