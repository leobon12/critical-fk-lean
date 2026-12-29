import CriticalFK.F01SphereDomain

/-! Spherical open partial homeomorphisms from continuous injections. -/
noncomputable section
open Set Topology
open IGBlueprint (Sph)

namespace CriticalFK.F01

def sphericalPartial {U : Set Sph} (hU : IsOpen U) {f : Sph → Sph}
    (hc : ContinuousOn f U) (hi : InjOn f U) : OpenPartialHomeomorph Sph Sph := by
  apply OpenPartialHomeomorph.ofContinuousOpenRestrict (hi.toPartialEquiv f U) hc _ hU
  intro V hV
  have hsub : (Subtype.val '' V : Set Sph) ⊆ U := by
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  have hop := isOpen_spherical_image (hU.isOpenMap_subtype_val V hV)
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

theorem sphericalPartial_source {U : Set Sph} (hU : IsOpen U) {f : Sph → Sph}
    (hc : ContinuousOn f U) (hi : InjOn f U) : (sphericalPartial hU hc hi).source = U := rfl

theorem sphericalPartial_target {U : Set Sph} (hU : IsOpen U) {f : Sph → Sph}
    (hc : ContinuousOn f U) (hi : InjOn f U) : (sphericalPartial hU hc hi).target = f '' U := rfl

end CriticalFK.F01
