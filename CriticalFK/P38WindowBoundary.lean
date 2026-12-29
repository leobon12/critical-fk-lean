import CriticalFK.P38CompactMeas
import CriticalFK.P202CarpetMeas

/-! Measurability of the spherical boundary of a bounded random open set. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory TopologicalSpace Metric IGBlueprint InteractingSLE
open scoped Classical

namespace CriticalFK.P38
open ST3

local instance : MeasurableSpace (Compacts Sphere) := borel _
local instance : BorelSpace (Compacts Sphere) := ⟨rfl⟩

theorem measurableSet_window_meets {O : Set ℂ} (hO : IsOpen O) :
    MeasurableSet {W : Window | (points W ∩ O).Nonempty} := by
  simpa only [inter_comm] using P202.meas_hit_window hO

theorem measurableSet_window_frontier_meets {O : Set ℂ} (hO : IsOpen O) :
    MeasurableSet {W : Window | (frontier (points W) ∩ O).Nonempty} := by
  simp only [P202.frontier_hit hO, ofPred_exists]
  exact MeasurableSet.iUnion fun i => (MeasurableSet.const _).inter
    ((P202.meas_hit_window (show IsOpen (P202.qBall i) from isOpen_ball)).inter
      (P202.meas_miss_window (show IsOpen (P202.qBall i) from isOpen_ball)))

theorem frontier_onSphere_of_bounded {W : Window}
    (hW : Bornology.IsBounded (points W)) :
    frontier (onSphere W) = pt '' frontier (points W) := by
  have he : pt ⁻¹' frontier (onSphere W) = frontier (points W) := by
    unfold pt
    rw [OnePoint.isOpenMap_coe.preimage_frontier_eq_frontier_preimage
      OnePoint.continuous_coe]
    change frontier ((OnePoint.some : ℂ → Sphere) ⁻¹'
      (OnePoint.some : ℂ → Sphere) '' points W) = _
    rw [preimage_image_eq _ OnePoint.coe_injective]
  have hc : closure (onSphere W) ⊆ pt '' closure (points W) :=
    closure_minimal (image_mono subset_closure)
      (hW.isCompact_closure.image OnePoint.continuous_coe).isClosed
  apply Subset.antisymm
  · intro p hp
    obtain ⟨z, _, rfl⟩ := hc (frontier_subset_closure hp)
    exact ⟨z, he ▸ hp, rfl⟩
  · rintro p ⟨z, hz, rfl⟩
    exact (show z ∈ pt ⁻¹' frontier (onSphere W) from he.symm ▸ hz)

def windowBoundary (W : Window) : Compacts Sphere :=
  ⟨frontier (onSphere W), isClosed_frontier.isCompact⟩

theorem measurable_windowBoundary {Ω : Type*} [MeasurableSpace Ω]
    {W : Ω → Window} (hW : Measurable W)
    (hb : ∀ ω, Bornology.IsBounded (points (W ω))) :
    Measurable fun ω => windowBoundary (W ω) := by
  apply measurable_compacts_of_hits
  intro O hO
  have he : {ω | ((windowBoundary (W ω) : Set Sphere) ∩ O).Nonempty} =
      W ⁻¹' {V | (frontier (points V) ∩ pt ⁻¹' O).Nonempty} := by
    ext ω
    change (frontier (onSphere (W ω)) ∩ O).Nonempty ↔ _
    rw [frontier_onSphere_of_bounded (hb ω)]
    exact image_inter_nonempty_iff
  rw [he]
  exact hW (measurableSet_window_frontier_meets (hO.preimage OnePoint.continuous_coe))

theorem measurable_windowBoundaryLoop {Ω : Type*} [MeasurableSpace Ω]
    {W : Ω → Window} (hW : Measurable W)
    (hb : ∀ ω, Bornology.IsBounded (points (W ω))) :
    Measurable fun ω => compactJordanReader (windowBoundary (W ω)) :=
  measurable_compactJordanReader.comp (measurable_windowBoundary hW hb)

theorem windowBoundaryLoop_eq {W : Window} (hW : JordanDisk (onSphere W)) :
    compactJordanReader (windowBoundary W) = (jordanBoundary (onSphere W) hW).val :=
  compactJordanReader_boundary hW

#print axioms measurable_windowBoundaryLoop
#print axioms windowBoundaryLoop_eq

end CriticalFK.P38
