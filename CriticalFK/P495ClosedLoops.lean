import CriticalFK.P495RecordCharts
import CriticalFK.P495CollarRegions

/-! P495: the open-side chart correspondence also lists precisely the noncentral loops of the closed side. -/
noncomputable section
open Set Topology
open scoped Classical
namespace CriticalFK.P495
open S48 S08 S09 ST3

theorem RecordGood.loop_closed_iff {r : CutRecord} (h : RecordGood r) (side : Bool)
    (j : Occurrence r.1.2.1) :
    (occurrenceLoop j).trace ⊆ sideDomain r.1.2.2.1 (recordSide r side) ↔
      occurrenceLoop j ≠ r.1.2.2.1 ∧
        (occurrenceLoop j).trace ⊆ closure (sideDomain r.1.2.2.1 (recordSide r side)) := by
  have hd := sideDomain_disjoint_trace h.central_simple h.central_planar (recordSide r side)
  constructor
  · intro hj
    refine ⟨?_, hj.trans subset_closure⟩
    intro he
    obtain ⟨z, hz⟩ := P170.trace_nonempty (occurrenceLoop j)
    exact hd.le_bot ⟨hj hz, he ▸ hz⟩
  · rintro ⟨hne, hj⟩ z hz
    rw [sideDomain_closure h.central_simple h.central_planar] at hj
    rcases hj hz with hs | hc
    · exact hs
    · obtain ⟨i, hi⟩ := h.central
      have hji : j ≠ i := fun he => hne (he ▸ hi)
      exact ((h.simple.2 j i hji).le_bot ⟨hz, hi.symm ▸ hc⟩).elim

theorem chart_closed_image {r : CutRecord} (h : RecordGood r) (side : Bool)
    (H : Sphere ≃ₜ Sphere)
    (hr : H '' (OnePoint.some '' Metric.sphere (0 : ℂ) 1) = r.1.2.2.1.trace)
    (ho : H '' (OnePoint.some '' Metric.ball (0 : ℂ) 1) =
      sideDomain r.1.2.2.1 (recordSide r side)) :
    H '' closedDisc = closure (sideDomain r.1.2.2.1 (recordSide r side)) := by
  rw [closedDisc_union, image_union, ho, hr, sideDomain_closure h.central_simple h.central_planar]

theorem record_chart_closed {r : CutRecord} (h : RecordGood r) (side : Bool) :
    ∃ H : Sphere ≃ₜ Sphere, PositiveSphere H ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) 1, H (OnePoint.some z) = closureExtension (r.2.2.1 side) z) ∧
      H '' (OnePoint.some '' Metric.sphere (0 : ℂ) 1) = r.1.2.2.1.trace ∧
      H '' (OnePoint.some '' Metric.ball (0 : ℂ) 1) = sideDomain r.1.2.2.1 (recordSide r side) ∧
      H '' closedDisc = closure (sideDomain r.1.2.2.1 (recordSide r side)) ∧
      ∃ b : Occurrence (r.2.2.2 side) ≃
          {i : Occurrence r.1.2.1 // occurrenceLoop i ≠ r.1.2.2.1 ∧
            (occurrenceLoop i).trace ⊆ closure (sideDomain r.1.2.2.1 (recordSide r side))},
        ∀ i, occurrenceLoop (b i).val = (occurrenceLoop i).map H ∧
          intrinsicLength r.1.1 (occurrenceLoop (b i).val) =
            r.2.1.1.1 * cutLength (sideDisk (recordPair r) side 0).1.1 (occurrenceLoop i) := by
  obtain ⟨H, hp, he, hr, ho, b, hb⟩ := record_chart h side
  let q := Equiv.subtypeEquivRight (fun j => h.loop_closed_iff side j)
  exact ⟨H, hp, he, hr, ho, chart_closed_image h side H hr ho, b.trans q, hb⟩

#print axioms record_chart_closed
end CriticalFK.P495
