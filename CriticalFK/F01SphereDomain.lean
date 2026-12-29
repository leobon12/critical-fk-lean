import CriticalFK.F01Invariance
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-! Local invariance of domain and chart construction with spherical source. -/
noncomputable section
open Set Metric Filter Topology
open IGBlueprint (Sph pt pole value)

namespace CriticalFK.F01

theorem isOpen_spherical_image {U : Set Sph} (hU : IsOpen U) {f : Sph → Sph}
    (hc : ContinuousOn f U) (hi : InjOn f U) : IsOpen (f '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨q, hq⟩ := exists_ne x
  obtain ⟨M, _, hM⟩ := exists_mobius_to_pole q
  have hxp : M x ≠ pole := fun he => hq (M.injective (hM.trans he.symm))
  let ψ : ℂ → Sph := fun z => M.symm (pt z)
  have hψ : Continuous ψ := M.symm.continuous.comp OnePoint.continuous_coe
  have hψi : Function.Injective ψ := M.symm.injective.comp OnePoint.coe_injective
  let V := ψ ⁻¹' U
  have hV : IsOpen V := hU.preimage hψ
  have hfc : ContinuousOn (f ∘ ψ) V := hc.comp hψ.continuousOn (mapsTo_preimage _ _)
  have hfi : InjOn (f ∘ ψ) V := hi.comp hψi.injOn (mapsTo_preimage _ _)
  have hO := isOpen_image_sphere hV hfc hfi
  have he : ψ (value (M x)) = x := by
    dsimp [ψ]
    rw [MoT.S16C7.pt_value hxp, M.symm_apply_apply]
  have hmem : f x ∈ (f ∘ ψ) '' V := ⟨value (M x), by change ψ _ ∈ U; rwa [he], by simp [he]⟩
  apply mem_of_superset (hO.mem_nhds hmem)
  rintro y ⟨z, hz, rfl⟩
  exact ⟨ψ z, hz, rfl⟩

theorem isOpen_spherical_image_complex {U : Set Sph} (hU : IsOpen U) {f : Sph → ℂ}
    (hc : ContinuousOn f U) (hi : InjOn f U) : IsOpen (f '' U) := by
  have h := isOpen_spherical_image hU (OnePoint.continuous_coe.comp_continuousOn hc)
    (OnePoint.coe_injective.injOn.comp hi (mapsTo_univ _ _))
  have he : pt ⁻¹' ((pt ∘ f) '' U) = f '' U := by
    ext z
    constructor
    · rintro ⟨x, hx, he⟩
      exact ⟨x, hx, OnePoint.coe_injective he⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
  exact he ▸ h.preimage OnePoint.continuous_coe

def sphericalChart {U : Set Sph} (hU : IsOpen U) {f : Sph → ℂ}
    (hc : ContinuousOn f U) (hi : InjOn f U) : OpenPartialHomeomorph Sph ℂ := by
  apply OpenPartialHomeomorph.ofContinuousOpenRestrict (hi.toPartialEquiv f U) hc _ hU
  intro V hV
  have hsub : (Subtype.val '' V : Set Sph) ⊆ U := by
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  have hop := isOpen_spherical_image_complex (hU.isOpenMap_subtype_val V hV)
    (hc.mono hsub) (hi.mono hsub)
  change IsOpen ((fun x : U => f x) '' V)
  have he : f '' (Subtype.val '' V : Set Sph) = (fun x : U => f x) '' V := by
    ext y
    constructor
    · rintro ⟨x, ⟨u, hu, rfl⟩, hy⟩
      exact ⟨u, hu, hy⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u.val, ⟨u, hu, rfl⟩, rfl⟩
  rwa [← he]

end CriticalFK.F01
