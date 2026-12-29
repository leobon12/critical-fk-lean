import CriticalFK.P38ConformalLayer
import CriticalFK.P201Good

/-! Transport of the connected-complement condition in a two-valued
coupling. Bounded windows let us pass between the plane and the sphere. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical

namespace CriticalFK.P38
open S10

theorem connected_plane_compl_of_sphere {W : Window}
    (hW : Bornology.IsBounded (points W))
    (hc : IsPreconnected (onSphere W)ᶜ) : IsConnected (points W)ᶜ := by
  apply (P201.connected_iff hW).2
  rintro ⟨s, hs, hn⟩
  obtain ⟨z, hz, hzw⟩ := not_subset.1 hn
  have hO : IsOpen (onSphere (P201.fu s)) :=
    OnePoint.isOpenMap_coe _ (P201.fu s).isOpen
  have hmeet : ((onSphere W)ᶜ ∩ onSphere (P201.fu s)).Nonempty := by
    refine ⟨pt z, ?_, z, hz, rfl⟩
    rintro ⟨w, hw, he⟩
    exact hzw (OnePoint.coe_injective he ▸ hw)
  have hf : frontier (onSphere (P201.fu s)) ⊆ onSphere W := by
    rw [frontier_onSphere_of_bounded (P201.fu_bdd s)]
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨w, hs hw, rfl⟩
  have hin : (onSphere W)ᶜ ⊆ onSphere (P201.fu s) :=
    hc.subset_of_closure_inter_subset hO hmeet (by
      rintro p ⟨hp, hpw⟩
      by_contra hn
      exact hpw (hf ⟨hp, by rwa [hO.interior_eq]⟩))
  have hpo : pole ∈ (onSphere W)ᶜ := by
    rintro ⟨w, _, he⟩
    exact OnePoint.coe_ne_infty _ he
  obtain ⟨w, _, he⟩ := hin hpo
  exact OnePoint.coe_ne_infty _ he

theorem connected_sphere_compl_of_plane {W : Window}
    (hW : Bornology.IsBounded (points W))
    (hc : IsConnected (points W)ᶜ) : IsConnected (onSphere W)ᶜ := by
  have hu : ¬ Bornology.IsBounded (points W)ᶜ := by
    intro hu
    have hh := hW.union hu
    rw [union_compl_self] at hh
    exact NormedSpace.unbounded_univ ℝ ℂ hh
  have he : (onSphere W)ᶜ = closure (pt '' (points W)ᶜ) := by
    rw [P202.closure_pt (K := (points W)ᶜ) W.isOpen.isClosed_compl hu]
    ext p
    induction p using OnePoint.rec with
    | infty => simp [onSphere, pt, pole]
    | coe z => simp [onSphere, pt, pole]
  rw [he]
  exact (hc.image _ OnePoint.continuous_coe.continuousOn).closure

theorem localCoord_lift {U V : Window} {f : ST3.Sphere → ST3.Sphere}
    (hf : IsUniformization f (onSphere U) (onSphere V))
    {z : ℂ} (hz : z ∈ points U) : f (pt z) = pt (localCoord f z) := by
  obtain ⟨w, _, hw⟩ := hf.2.2.1.mapsTo ⟨z, hz, rfl⟩
  change f (pt z) = pt (value (f (pt z)))
  rw [← hw]
  rfl

theorem conformalPullLayer_sphere_image_off {U V : Window}
    {f : ST3.Sphere → ST3.Sphere}
    (hf : IsUniformization f (onSphere U) (onSphere V)) (A : Layer) :
    f '' onSphere (P201.off U (conformalPullLayer U V (localCoord f) A)) =
      onSphere (P201.off V A) := by
  have hm := conformalPullLayer_image_off (conformal_localCoord hf) A
  apply Subset.antisymm
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    rw [localCoord_lift hf hz.1]
    exact ⟨localCoord f z, hm ▸ ⟨z, hz, rfl⟩, rfl⟩
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨z, hz, he⟩ := hm.symm ▸ hw
    refine ⟨pt z, ⟨z, hz, rfl⟩, ?_⟩
    rw [localCoord_lift hf hz.1, he]

theorem conformalPullLayer_connected {U V : Window}
    (hU : Bornology.IsBounded (points U)) (hV : Bornology.IsBounded (points V))
    (f : ST3.Sphere ≃ₜ ST3.Sphere)
    (hf : IsUniformization f (onSphere U) (onSphere V)) {A : Layer}
    (hc : IsConnected (A.trace ∪ (points V)ᶜ)) :
    IsConnected ((conformalPullLayer U V (localCoord f) A).trace ∪ (points U)ᶜ) := by
  have off_compl (W : Window) (B : Layer) :
      (points (P201.off W B))ᶜ = B.trace ∪ (points W)ᶜ := by
    ext z
    change ¬ (z ∈ points W ∧ z ∉ B.trace) ↔ z ∈ B.trace ∨ z ∉ points W
    tauto
  rw [← off_compl] at hc ⊢
  apply connected_plane_compl_of_sphere (hU.subset (P201.off_le _ _))
  have hs := connected_sphere_compl_of_plane (hV.subset (P201.off_le _ _)) hc
  have he : f ⁻¹' onSphere (P201.off V A) =
      onSphere (P201.off U (conformalPullLayer U V (localCoord f) A)) := by
    rw [← conformalPullLayer_sphere_image_off hf A, preimage_image_eq _ f.injective]
  have ht := f.isPreconnected_preimage.2 hs.isPreconnected
  rwa [preimage_compl, he] at ht

#print axioms connected_plane_compl_of_sphere
#print axioms conformalPullLayer_connected

end CriticalFK.P38
