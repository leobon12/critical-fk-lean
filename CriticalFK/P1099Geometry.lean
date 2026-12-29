import CriticalFK.P38CellContainment
import IGBlueprint.Lib.N4_6Component

/-! Component geometry for the canonical comparison layer. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open SupercriticalConformalCovariance (IsConformalBijection)
open scoped Classical
namespace CriticalFK.P1099
open S10

/-- Taking the component of an intersection can first be localized to the
two components containing the probe. -/
theorem component_inter {U V : Set ℂ} {z : ℂ} (hz : z ∈ U ∩ V) :
    connectedComponentIn (U ∩ V) z = connectedComponentIn
      (connectedComponentIn U z ∩ connectedComponentIn V z) z := by
  apply Subset.antisymm
  · exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hz) (fun x hx =>
        ⟨connectedComponentIn_mono z inter_subset_left hx,
          connectedComponentIn_mono z inter_subset_right hx⟩)
  · exact connectedComponentIn_mono z (inter_subset_inter
      (connectedComponentIn_subset U z) (connectedComponentIn_subset V z))

/-- Simply connected complementary components persist under union of the
two relatively closed sets. Neither complement need be connected. -/
theorem union_cells {A B : Set ℂ}
    (hA : IsOpen (H \ A)) (hB : IsOpen (H \ B))
    (sA : ∀ z ∈ H \ A, IsSimplyConnected (connectedComponentIn (H \ A) z))
    (sB : ∀ z ∈ H \ B, IsSimplyConnected (connectedComponentIn (H \ B) z)) :
    ∀ z ∈ H \ (A ∪ B),
      IsSimplyConnected (connectedComponentIn (H \ (A ∪ B)) z) := by
  intro z hz
  have he : H \ (A ∪ B) = (H \ A) ∩ (H \ B) := by
    ext x
    simp only [Set.mem_sdiff, mem_union, mem_inter_iff, not_or]
    tauto
  have hz' : z ∈ (H \ A) ∩ (H \ B) := he ▸ hz
  rw [he, component_inter hz']
  exact Lib.N4_6Component.simplyConnected_inter_component
    hA.connectedComponentIn hB.connectedComponentIn (sA z hz'.1) (sB z hz'.2)
    ((connectedComponentIn_subset _ _).trans sdiff_subset)
    ⟨mem_connectedComponentIn hz'.1, mem_connectedComponentIn hz'.2⟩

/-- A component pulled back to the half-plane maps into the physical cell
containing the image of its probe; compact containment then transfers. -/
theorem compact_component {U : Window} {φ : ℂ → ℂ}
    (hφ : IsConformalBijection φ (points hWin) (points U))
    {A : Layer} (hA : P38.CellsInside U A) {z : ℂ}
    (hz : z ∈ H \ P25.setH φ A.trace) :
    closure (pt '' (φ '' connectedComponentIn (H \ P25.setH φ A.trace) z)) ⊆
      onSphere U := by
  have hz' : φ z ∈ points U \ A.trace :=
    (P25.setH_compl hφ A.trace ▸ hz).2
  obtain ⟨i, hi⟩ := P202.exists_cell hz'
  have hi' := P202.index_of_mem hi
  have hsub : φ '' connectedComponentIn (H \ P25.setH φ A.trace) z ⊆
      points (cell U A i) := by
    have hc : ContinuousOn φ (H \ P25.setH φ A.trace) :=
      hφ.1.continuousOn.mono sdiff_subset
    have him := hc.image_connectedComponentIn_subset hz
    have hmap : φ '' (H \ P25.setH φ A.trace) ⊆ points U \ A.trace := by
      rintro _ ⟨w, hw, rfl⟩
      exact (P25.setH_compl hφ A.trace ▸ hw).2
    have hm := him.trans (connectedComponentIn_mono (φ z) hmap)
    rw [P202.points_cell hi'] at hi ⊢
    rwa [connectedComponentIn_eq hi]
  exact (closure_mono (image_mono hsub)).trans (hA i hi')

end CriticalFK.P1099
