import CriticalFK.P39Jordan
import CriticalFK.ST3Soup
import IGBlueprint.Lib.N28_1JordanGeom

noncomputable section
open Set Topology
namespace CriticalFK.P39
open ST3 InteractingSLE.WangWu

theorem inside_eq_loopInterior {a : Loop} (ha : a.IsSimple)
    (hinfty : OnePoint.infty ∉ a.trace) :
    OnePoint.some '' jordanIn (planeTrace a) = loopInterior a := by
  classical
  have hJ := planeTrace_jordan ha hinfty
  have ht : OnePoint.some '' planeTrace a = a.trace := by
    ext x
    induction x using OnePoint.rec with
    | infty => simp [hinfty]
    | coe z => simp [planeTrace, OnePoint.coe_injective.mem_set_image]
  let I : Set Sphere := OnePoint.some '' jordanIn (planeTrace a)
  let K : Set Sphere := OnePoint.some '' closure (jordanIn (planeTrace a))
  let S := connectedComponentIn a.traceᶜ (OnePoint.infty : Sphere)
  have hK : K = I ∪ a.trace := by
    simp only [K, closure_jordanIn hJ, image_union, ht, I]
  have hIo : IsOpen I := OnePoint.isOpenMap_coe _ (isOpen_jordanIn hJ)
  have hKc : IsClosed K :=
    ((isBounded_jordanIn hJ).isCompact_closure.image OnePoint.continuous_coe).isClosed
  have hItrace : Disjoint I a.trace := by
    rw [← ht]
    apply Set.disjoint_left.mpr
    rintro x ⟨z, hz, rfl⟩ ⟨w, hw, he⟩
    exact hz.1 (OnePoint.coe_injective he ▸ hw)
  have hp : OnePoint.infty ∈ S := mem_connectedComponentIn hinfty
  have hS : S ⊆ Kᶜ := by
    have hsub : S ⊆ I ∪ Kᶜ := by
      intro x hx
      by_cases hi : x ∈ I
      · exact Or.inl hi
      · right
        rw [hK]
        exact fun h => h.elim hi (connectedComponentIn_subset _ _ hx)
    have hd : Disjoint I Kᶜ := Set.disjoint_left.mpr fun x hx hn => hn (hK ▸ Or.inl hx)
    rcases IsPreconnected.subset_or_subset hIo hKc.isOpen_compl hd hsub
      isPreconnected_connectedComponentIn with h | h
    · exact (OnePoint.infty_notMem_image_coe (h hp)).elim
    · exact h
  apply subset_antisymm
  · intro x hx
    change x ∉ a.trace ∪ S
    rintro (htx | hsx)
    · exact Set.disjoint_left.mp hItrace hx htx
    · exact hS hsx (hK ▸ Or.inl hx)
  · intro x hx
    change x ∉ a.trace ∪ S at hx
    have hxt : x ∉ a.trace := fun h => hx (Or.inl h)
    have hxs : x ∉ S := fun h => hx (Or.inr h)
    induction x using OnePoint.rec with
    | infty => exact (hxs hp).elim
    | coe z =>
      by_cases hz : z ∈ jordanIn (planeTrace a)
      · exact ⟨z, hz, rfl⟩
      · have hzo : z ∈ jordanOut (planeTrace a) := by
          have hzc : z ∈ (planeTrace a)ᶜ := hxt
          rw [compl_eq_jordanIn_union_jordanOut] at hzc
          exact hzc.resolve_left hz
        have hmem := IGBlueprint.Lib.N30_1RayLoops.pt_mem_unboundedComp_of_jordanOut hJ hzo
        change OnePoint.some z ∈ connectedComponentIn
          (OnePoint.some '' planeTrace a)ᶜ (OnePoint.infty : Sphere) at hmem
        rw [ht] at hmem
        exact (hxs hmem).elim

end CriticalFK.P39
