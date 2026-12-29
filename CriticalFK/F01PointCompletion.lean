import Mathlib.Topology.Separation.Hausdorff

/-! Injectivity survives continuous completion at one missing point. -/

noncomputable section
open Set Filter Topology

namespace CriticalFK.F01

theorem injective_of_injOn_compl_singleton {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space X] {p : X} [NeBot (𝓝[≠] p)] {f : X → Y}
    (hc : ContinuousAt f p) (hi : InjOn f ({p}ᶜ))
    (hop : ∀ V : Set X, IsOpen V → p ∉ V → IsOpen (f '' V)) : Function.Injective f := by
  have hsep : ∀ y, y ≠ p → f p ≠ f y := by
    intro y hy hfy
    obtain ⟨U, V, hU, hV, hpU, hyV, hUV⟩ := t2_separation hy.symm
    have hpV : p ∉ V := fun h => Set.disjoint_left.mp hUV hpU h
    have hyimage : f p ∈ f '' V := ⟨y, hyV, hfy.symm⟩
    have htarget : f ⁻¹' (f '' V) ∈ 𝓝 p := hc ( (hop V hV hpV).mem_nhds hyimage)
    have hnear : U ∩ f ⁻¹' (f '' V) ∈ 𝓝 p := inter_mem (hU.mem_nhds hpU) htarget
    have hpunct : (U ∩ f ⁻¹' (f '' V)) ∩ ({p}ᶜ) ∈ 𝓝[≠] p :=
      inter_mem (mem_nhdsWithin_of_mem_nhds hnear) self_mem_nhdsWithin
    obtain ⟨z, ⟨hzU, hzimage⟩, hznp⟩ := Filter.nonempty_of_mem hpunct
    obtain ⟨w, hwV, hwz⟩ := hzimage
    have hwnp : w ∈ ({p}ᶜ : Set X) := fun hw => hpV (hw ▸ hwV)
    have hwz' : w = z := hi hwnp hznp hwz
    exact Set.disjoint_left.mp hUV hzU (hwz' ▸ hwV)
  intro x y h
  by_cases hx : x = p
  · subst x
    by_contra hy
    exact hsep y (fun he => hy he.symm) h
  by_cases hy : y = p
  · subst y
    exact (hsep x hx h.symm).elim
  exact hi hx hy h

end CriticalFK.F01
