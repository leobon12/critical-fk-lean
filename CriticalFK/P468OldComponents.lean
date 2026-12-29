import CriticalFK.P468OldPartition
import CriticalFK.P468TreeBoundary
import IGBlueprint.Lib.N20_0ExteriorBoundary

/-! Old-side disks are complementary components of the alternating boundary set. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT IGBlueprint.Lib
open scoped ENNReal Classical
namespace CriticalFK.P468
open P25

def ribbonOff (ω : Om) : Set Sph := half \ ((ω []).trace ∪ evenRims ω)

theorem old_regions_sub_off {ω : Om} {ν : Nd}
    (hν : cuttingTree.bd beadInterior ω ν) : cuttingTree.cs ν ω ⊆ ribbonOff ω := by
  obtain ⟨s, σ, k, hσ, rfl⟩ := bd_old hν
  intro z hz
  refine ⟨?_, ?_⟩
  · obtain ⟨w, hw, rfl⟩ := hz
    exact (cuttingTree_ok.gd _ _).maps hw
  · rintro (ht | he)
    · exact disjoint_left.1 (occupied_avoids_root (by simp) hν.2) hz ht
    · simp only [evenRims, mem_iUnion] at he
      obtain ⟨t, τ, j, hτ, _, hj, he⟩ := he
      exact disjoint_left.1 (old_regions_avoid_frontier hν (old_bd hτ hj)) hz he

theorem old_regions_frontier {ω : Om} (hg : TreeGeometry ω) (hp : TreePockets ω) {ν : Nd}
    (hν : cuttingTree.bd beadInterior ω ν) : frontier (cuttingTree.cs ν ω) ⊆ (ribbonOff ω)ᶜ := by
  obtain ⟨s, σ, k, hσ, rfl⟩ := bd_old hν
  intro z hz ho
  by_cases he : Even σ.length
  · exact ho.2 (Or.inr (mem_evenRims hσ he hν.2 hz))
  · rcases odd_disk_rim_cover hσ he hg hp hν.2 hz with hf | ht
    · exact disjoint_left.1 (disjoint_frontier_iff_isOpen.2 (OnePoint.isOpenEmbedding_coe.isOpenMap _ QuantumZipper.isOpen_H)) hf ho.1
    · exact ho.2 ht

theorem old_regions_connected (ν : Nd) (ω : Om) : IsConnected (cuttingTree.cs ν ω) :=
  N11_4.isConnected_half.image _ ((cuttingTree_ok.gd ν ω).cont.mono subset_closure)

theorem old_component_eq {ω : Om} (hg : TreeGeometry ω) (hp : TreePockets ω) {ν : Nd}
    (hν : cuttingTree.bd beadInterior ω ν) {z : Sph} (hz : z ∈ cuttingTree.cs ν ω) :
    cuttingTree.cs ν ω = connectedComponentIn (ribbonOff ω) z := by
  simpa only [compl_compl] using N20_0.component_eq_of_frontier
    (cuttingTree_ok.cs_open ν ω) (old_regions_connected ν ω).isPreconnected hz
    (show cuttingTree.cs ν ω ⊆ ((ribbonOff ω)ᶜ)ᶜ by
      simpa only [compl_compl] using old_regions_sub_off hν)
    (old_regions_frontier hg hp hν)

theorem old_regions_component {ω : Om} (hg : TreeGeometry ω) (hp : TreePockets ω) {ν : Nd}
    (hν : cuttingTree.bd beadInterior ω ν) : IsComp (ribbonOff ω) (cuttingTree.cs ν ω) := by
  obtain ⟨z, hz⟩ := (old_regions_connected ν ω).nonempty
  exact ⟨z, old_regions_sub_off hν hz, old_component_eq hg hp hν hz⟩

end CriticalFK.P468

#print axioms CriticalFK.P468.old_regions_component
