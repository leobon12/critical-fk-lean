import CriticalFK.P37HullPlane
import Mathlib.Topology.Compactification.OnePoint.Basic

noncomputable section
open Set Topology
namespace CriticalFK.P37

theorem embedded_hull_nonseparating {K : Set Sphere} (hK : IsEmbeddedHull K)
    (z : Sphere) (hz : z ∉ K) :
    IsCompact K ∧ IsConnected K ∧ IsConnected Kᶜ := by
  obtain ⟨C, hne, hC, hconv, e, he, her⟩ := hK
  letI : CompactSpace C := isCompact_iff_compactSpace.mp hC
  have hcK : IsCompact K := her ▸ isCompact_range he.continuous
  have hnK : IsConnected K := by
    rw [← her, ← image_univ]
    haveI : ConnectedSpace C := isConnected_iff_connectedSpace.mp (hconv.isConnected hne)
    exact isConnected_univ.image _ he.continuous.continuousOn
  obtain ⟨ψ, hψ, hr⟩ := MoT.Pf.S01_M2.exists_chart z
  let k : ℂ ≃ₜ ({z}ᶜ : Set Sphere) :=
    hψ.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr)
  have hk (w : ℂ) : (k w).val = ψ w := rfl
  have hez (c : C) : e c ≠ z := fun h => hz (her ▸ ⟨c, h⟩)
  let e' : C → ℂ := fun c => k.symm ⟨e c, hez c⟩
  have he'c : Continuous e' := k.symm.continuous.comp (he.continuous.subtype_mk _)
  have he'i : Function.Injective e' := by
    intro c d h
    exact he.injective (congrArg Subtype.val (k.symm.injective h))
  have he' : IsEmbedding e' := (he'c.isClosedEmbedding he'i).isEmbedding
  have heψ (c : C) : ψ (e' c) = e c := by
    rw [← hk]
    exact congrArg Subtype.val (k.apply_symm_apply ⟨e c, hez c⟩)
  have hrange : range e' = ψ ⁻¹' K := by
    ext w
    constructor
    · rintro ⟨c, rfl⟩
      rw [mem_preimage, heψ, ← her]
      exact mem_range_self c
    · intro hw
      obtain ⟨c, hc⟩ := her.symm ▸ hw
      exact ⟨c, hψ.injective ((heψ c).trans hc)⟩
  have hplane : IsPreconnected (ψ ⁻¹' Kᶜ) := by
    simpa only [hrange, preimage_compl] using Hull.planar_complement C hne hC hconv e' he'
  have hpic : IsPreconnected (ψ '' (ψ ⁻¹' Kᶜ)) := hplane.image _ hψ.continuous.continuousOn
  have hdense : DenseRange ψ := by
    let H := OnePoint.equivOfIsEmbeddingOfRangeEq z ψ hψ.isEmbedding hr
    have hd := H.surjective.denseRange.comp OnePoint.denseRange_coe H.continuous
    exact hd
  refine ⟨hcK, hnK, ⟨⟨z, hz⟩, hpic.subset_closure (image_preimage_subset _ _) ?_⟩⟩
  intro w hw
  rw [mem_closure_iff]
  intro V hV hwV
  obtain ⟨v, ⟨hvV, hvK⟩, hvψ⟩ := hdense.inter_open_nonempty
    (V ∩ Kᶜ) (hV.inter hcK.isClosed.isOpen_compl) ⟨w, hwV, hw⟩
  obtain ⟨u, rfl⟩ := hvψ
  exact ⟨ψ u, hvV, u, hvK, rfl⟩

end CriticalFK.P37
