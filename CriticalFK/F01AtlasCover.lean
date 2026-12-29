import CriticalFK.F01Atlas

/-! A covering family with holomorphic transition maps gives a complex atlas. -/
noncomputable section
open Set

namespace CriticalFK.F01
variable {X ι : Type*} [TopologicalSpace X]

def ComplexAtlas.ofCover (c : ι → OpenPartialHomeomorph X ℂ)
    (hcover : ∀ x : X, ∃ i, x ∈ (c i).source)
    (hc : ∀ i j, DifferentiableOn ℂ (fun z => c j ((c i).symm z)) (overlap (c i) (c j))) :
    ComplexAtlas X where
  charts := range c
  cover := fun x => by
    obtain ⟨i, hi⟩ := hcover x
    exact ⟨c i, mem_range_self i, hi⟩
  compatible := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact hc i j

theorem ComplexAtlas.ofCover_mem (c : ι → OpenPartialHomeomorph X ℂ)
    (hcover : ∀ x : X, ∃ i, x ∈ (c i).source)
    (hc : ∀ i j, DifferentiableOn ℂ (fun z => c j ((c i).symm z)) (overlap (c i) (c j)))
    (i : ι) : c i ∈ (ComplexAtlas.ofCover c hcover hc).charts := mem_range_self i

end CriticalFK.F01
