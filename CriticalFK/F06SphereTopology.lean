import CriticalFK.F06Definitions
import MoT.Pf.S01_M1

/-! # The proved sphere topology used by the tiling extension -/

open Set Function Topology MoT.Top.Moore

namespace CriticalFK.F06

/-- Complementary-component membership is invariant under homeomorphism. -/
theorem off_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {A : Set X} {a b : X} (h : Off A a b) :
    Off (e '' A) (e a) (e b) := by
  have ha : a ∈ Aᶜ := connectedComponentIn_nonempty_iff.1 ⟨b, h⟩
  have himage := e.image_connectedComponentIn ha
  rw [image_compl_eq e.bijective] at himage
  change e b ∈ connectedComponentIn (e '' A)ᶜ (e a)
  exact himage ▸ mem_image_of_mem e h

/-- Transport the actual topological properties, rather than assuming them for a sphere. -/
theorem sphereLike_of_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (h : SphereLike Y) : SphereLike X := by
  have := h.compact
  have := h.metrizable
  have := h.connected
  have := h.locPath
  have := h.nontrivial
  refine
    { compact := e.symm.compactSpace
      metrizable := e.isEmbedding.metrizableSpace
      connected := e.symm.surjective.connectedSpace e.symm.continuous
      locPath := e.symm.locallyPathConnectedSpace
      nontrivial := ?_
      noCut := ?_
      jan := ?_
      sep := ?_ }
  · obtain ⟨a, b, hab⟩ := exists_pair_ne Y
    exact ⟨e.symm a, e.symm b, e.symm.injective.ne hab⟩
  · intro x
    have hx : e ⁻¹' ({e x}ᶜ : Set Y) = {x}ᶜ := by ext z; simp
    rw [← hx]
    exact e.isPreconnected_preimage.2 (h.noCut (e x))
  · intro A B hA hB hAB a b ha hb
    have hAB' : IsPreconnected (e '' A ∩ e '' B) := by
      rw [← image_inter e.injective]
      exact hAB.image e e.continuous.continuousOn
    have h' := h.jan (e '' A) (e '' B) (e.isClosedMap A hA) (e.isClosedMap B hB)
      hAB' (e a) (e b) (off_homeomorph e ha) (off_homeomorph e hb)
    rw [← image_union] at h'
    have h'' := off_homeomorph e.symm h'
    simpa only [image_image, Function.comp_def, e.symm_apply_apply, image_id'] using h''
  · intro J hJ hc
    obtain ⟨γ, hγ, hi, rfl⟩ := hJ
    have hJ' : IsSCC (e '' range γ) :=
      ⟨e ∘ γ, e.continuous.comp hγ, e.injective.comp hi, range_comp e γ⟩
    apply h.sep _ hJ'
    rw [← image_compl_eq e.bijective]
    exact hc.image e e.continuous.continuousOn

/-- A compiled witness for the sphere properties used by the extension theorem. -/
theorem sphereLike_sphere : SphereLike Sphere := by
  have hs : ∀ a : Sphere, {b | (⊥ : Setoid Sphere) a b} = {a} := fun a => by
    ext b
    exact ⟨fun h => (Eq.symm h : b = a), fun h => (Eq.symm h : a = b)⟩
  have h : SphereLike (Quotient (⊥ : Setoid Sphere)) :=
    MoT.Pf.S01_M1.sphereLike_quotient ⊥ isClosed_diagonal
      (fun a => hs a ▸ isConnected_singleton)
      (fun a => hs a ▸ MoT.Pf.S01_M1.isConnected_compl_point a)
  let e : Sphere ≃ₜ Quotient (⊥ : Setoid Sphere) :=
    { toFun := Quotient.mk ⊥
      invFun := Quotient.lift id fun _ _ h => h
      left_inv := fun _ => rfl
      right_inv := fun z => by
        obtain ⟨w, rfl⟩ := Quotient.mk_surjective z
        rfl
      continuous_toFun := continuous_quotient_mk'
      continuous_invFun := continuous_id.quotient_lift _ }
  exact sphereLike_of_homeomorph e h

/-- Every topological sphere satisfies the hypotheses of the proved tiling machinery. -/
theorem sphereLike_of_isTopSphere {X : Type*} [TopologicalSpace X]
    (hX : IsTopSphere X) : SphereLike X := by
  obtain ⟨e⟩ := hX
  exact sphereLike_of_homeomorph e sphereLike_sphere

end CriticalFK.F06
