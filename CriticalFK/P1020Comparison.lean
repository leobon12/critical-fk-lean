import CriticalFK.P1020Interfaces
import CriticalFK.P38BoundarySeparation

/-! Finished extremal/endpoint assembly, separated from both kernel
composition and construction of the canonical comparison layer. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1020
open S10

/-- The canonical compact component excludes even a single endpoint
impression of the side produced by the chordal coupling. -/
theorem sideProbe_null (hX : X6.Extremal) (D : DiskSample)
    (N : SideProbe D) (C : ComparisonLayer D N) : D.P N.G = 0 := by
  have hfield := P25.isGFF_fieldH N.conformal D.bounded.2 D.measurable_h D.law_h
  have hK : 0 < 2 * heightGap := mul_pos (by norm_num) P201.gap_pos
  have hv : ∀ᵐ ω ∂D.P, ω ∈ N.G →
      ∀ y ∈ connectedComponentIn (H \ N.B ω) N.z, y ∉ C.A ω →
        N.σ * C.vA ω y ≤ N.σ * N.v ω y := by
    filter_upwards [C.values, N.bound] with ω hA hB hG y hy hya
    have hval := abs_le.mp (hA y ⟨(connectedComponentIn_subset _ _ hy).1, hya⟩)
    have hupper : N.σ * C.vA ω y ≤ 2 * heightGap := by
      rcases N.sign with hs | hs <;> rw [hs]
      · simpa using hval.2
      · linarith [hval.1]
    exact hupper.trans (hB hG y hy)
  have hsub := ae_component_subset hX C.record N.record (C.record ⊔ N.record)
    D.P (fun ω => P25.fieldH N.conformal D.c (D.h ω)) C.A N.B C.gA N.g C.gC
    C.vA N.v C.vC hfield C.local_set N.local_set C.union_set
    le_sup_left le_sup_right (2 * heightGap) hK C.bounded N.z N.z_inside
    C.avoids N.G N.success N.avoids N.σ N.sign hv
  have hc : ∀ᵐ ω ∂D.P, ω ∈ N.G →
      closure ((fun y => pt (N.chart y)) '' connectedComponentIn (H \ C.A ω) N.z) ⊆
        onSphere D.U := by
    filter_upwards [C.compact] with ω hω _
    simpa only [image_image, Function.comp_def] using hω
  have he : ∀ᵐ ω ∂D.P, ω ∈ N.G →
      (closure ((fun y => pt (N.chart y)) '' connectedComponentIn (H \ N.B ω) N.z) ∩
        frontier (onSphere D.U)).Nonempty := by
    simpa only [image_image, Function.comp_def] using N.endpoint
  have hno := ae_no_contact_of_component_subset D.P C.A N.B N.z N.G
    (fun _ y => pt (N.chart y)) (fun _ => onSphere D.U)
    (ae_of_all _ fun _ => P38.sphereWindow_isOpen D.U) hc hsub he
  exact measure_eq_zero_iff_ae_notMem.mpr hno

#print axioms sideProbe_null

end CriticalFK.P1020
