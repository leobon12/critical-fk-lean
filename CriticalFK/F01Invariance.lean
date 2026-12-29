import CriticalFK.F01Mobius
import IGBlueprint.Lib.N11_4TfrDom

/-! The planar invariance-of-domain theorem, with a spherical target. -/

noncomputable section
open Set Filter Topology
open IGBlueprint (Sph pt pole value)

namespace CriticalFK.F01

theorem isOpen_image_sphere {U : Set ℂ} (hU : IsOpen U) {f : ℂ → Sph}
    (hc : ContinuousOn f U) (hi : InjOn f U) : IsOpen (f '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨q, hq⟩ := exists_ne (f x)
  obtain ⟨M, _, hM⟩ := exists_mobius_to_pole q
  have hfin : M (f x) ≠ pole := by
    intro h
    exact hq (M.injective (hM.trans h.symm))
  let V : Set ℂ := U ∩ (fun z => M (f z)) ⁻¹' ({pole} : Set Sph)ᶜ
  have hV : IsOpen V :=
    (M.continuous.comp_continuousOn hc).isOpen_inter_preimage hU isClosed_singleton.isOpen_compl
  have hxV : x ∈ V := ⟨hx, hfin⟩
  let g : ℂ → ℂ := fun z => value (M (f z))
  have hgc : ContinuousOn g V := by
    intro z hz
    have hzfin : M (f z) ≠ pole := hz.2
    exact (MoT.S16C7.value_cont hzfin).comp_continuousWithinAt (f := fun w => M (f w))
      ((M.continuous.comp_continuousOn hc).mono inter_subset_left z hz)
  have hgi : InjOn g V := by
    intro z hz w hw he
    apply hi hz.1 hw.1
    apply M.injective
    have hzfin : M (f z) ≠ pole := hz.2
    have hwfin : M (f w) ≠ pole := hw.2
    exact (MoT.S16C7.pt_value hzfin).symm.trans
      ((congrArg pt he).trans (MoT.S16C7.pt_value hwfin))
  have hO : IsOpen (M ⁻¹' (pt '' (g '' V))) :=
    (OnePoint.isOpenMap_coe _ (IGBlueprint.Lib.N11_4Tfr.isOpen_image hV hgc hgi)).preimage
      M.continuous
  apply mem_of_superset (hO.mem_nhds ?_)
  · rintro y ⟨_, ⟨z, hz, rfl⟩, he⟩
    exact ⟨z, hz.1, M.injective ((MoT.S16C7.pt_value hz.2).symm.trans he)⟩
  · exact ⟨g x, ⟨x, hxV, rfl⟩, MoT.S16C7.pt_value hfin⟩

theorem openEmbedding_into_sphere {U : Set ℂ} (hU : IsOpen U) {f : U → Sph}
    (hc : Continuous f) (hi : Function.Injective f) : IsOpenEmbedding f := by
  classical
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap hc hi
  intro V hV
  let F : ℂ → Sph := fun z => if hz : z ∈ U then f ⟨z, hz⟩ else pole
  have he : ∀ z : U, F z.val = f z := fun z => dif_pos z.property
  have hFc : ContinuousOn F U := by
    rw [continuousOn_iff_continuous_restrict]
    exact hc.congr (fun z => (he z).symm)
  have hFi : InjOn F U := by
    intro z hz w hw h
    have he' : f ⟨z, hz⟩ = f ⟨w, hw⟩ := by simpa only [F, dif_pos hz, dif_pos hw] using h
    exact congrArg Subtype.val (hi he')
  have hVo := hU.isOpenMap_subtype_val V hV
  have hVU : (Subtype.val '' V : Set ℂ) ⊆ U := by rintro z ⟨w, _, rfl⟩; exact w.property
  have hO := isOpen_image_sphere hVo (hFc.mono hVU) (hFi.mono hVU)
  convert hO using 1
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z.val, ⟨z, hz, rfl⟩, he z⟩
  · rintro ⟨z, ⟨w, hw, rfl⟩, he'⟩
    exact ⟨w, hw, (he w).symm.trans he'⟩

theorem openEmbedding_into_spherical_space {X : Type*} [TopologicalSpace X]
    (e : X ≃ₜ Sph) {U : Set ℂ} (hU : IsOpen U) {f : U → X}
    (hc : Continuous f) (hi : Function.Injective f) : IsOpenEmbedding f := by
  have h := openEmbedding_into_sphere hU (e.continuous.comp hc) (e.injective.comp hi)
  exact (e.comp_isOpenEmbedding_iff).mp h

end CriticalFK.F01
