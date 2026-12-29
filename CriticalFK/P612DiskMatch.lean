import CriticalFK.P612DiskHole
import CriticalFK.P612Cap
import IGBlueprint.Lib.N77_2FinLift

/-! P612: the outside comparison in the charts of the two marked disks. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric IGBlueprint MoT
namespace CriticalFK.P612
open S49 ST3

def diskOutside (L : Loop) : Set ℂ := closedBall 0 1 ∩ flat (outer L)

theorem diskOutside_sphere (L : Loop) :
    pt '' diskOutside L = closure disc ∩ outer L := by
  rw [Lib.N77_2Fin.closure_disc_eq]
  ext z
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨⟨u, hu.1, rfl⟩, hu.2⟩
  · rintro ⟨⟨u, hu, rfl⟩, ho⟩
    exact ⟨u, ⟨hu, ho⟩, rfl⟩

theorem rootChart_outside {w : ℂ} {K : Set ℂ} {L : Loop}
    (hc : IsCompact K) (hs : K ⊆ H) (hw : w ∈ interior K)
    (hL : L.IsSimple) (hsub : L.trace ⊆ pt '' points pWin) (h0 : S08.surroundsZero L)
    (hfr : rootH w '' flat L.trace = frontier K) :
    (rootChart w (hs (interior_subset hw))) ⁻¹' (closure half \ pt '' K) =
      pt '' diskOutside L := by
  rw [preimage_sdiff, rootChart_hole hc hs hw hL hsub h0 hfr, diskOutside_sphere]
  have he : (rootChart w (hs (interior_subset hw))) ⁻¹' closure half = closure disc := by
    rw [← rootChart_closed (hs (interior_subset hw))]
    exact preimage_image_eq _ (rootChart _ _).injective
  rw [he]
  exact Set.sdiff_compl

def diskCompare (w w' : ℂ) (hw : w ∈ H) (hw' : w' ∈ H) (φ : ℂ → ℂ) : SphereMap :=
  diskChart w' hw' ∘ atInfinity φ ∘ rootChart w hw

theorem diskCompare_bij {w w' : ℂ} {K K' : Set ℂ} {L L' : Loop}
    {h k : HField} {φ : ℂ → ℂ} (M : S41.OutsideMatch h k K K' φ)
    (Hh : FineLengths h) (Hk : FineLengths k)
    (hc : IsCompact K) (hs : K ⊆ H) (hw : w ∈ interior K)
    (hc' : IsCompact K') (hs' : K' ⊆ H) (hw' : w' ∈ interior K')
    (hL : L.IsSimple) (hsub : L.trace ⊆ pt '' points pWin) (h0 : S08.surroundsZero L)
    (hL' : L'.IsSimple) (hsub' : L'.trace ⊆ pt '' points pWin) (h0' : S08.surroundsZero L')
    (hfr : rootH w '' flat L.trace = frontier K)
    (hfr' : rootH w' '' flat L'.trace = frontier K') :
    BijOn (diskCompare w w' (hs (interior_subset hw)) (hs' (interior_subset hw')) φ)
      (pt '' diskOutside L) (pt '' diskOutside L') := by
  have he := rootChart_outside hc hs hw hL hsub h0 hfr
  have he' := rootChart_outside hc' hs' hw' hL' hsub' h0' hfr'
  have hb := (rootChart w (hs (interior_subset hw))).bijective.bijOn_preimage
    (t := closure half \ pt '' K)
  rw [he] at hb
  have hb' := (rootChart w' (hs' (interior_subset hw'))).bijective.bijOn_preimage
    (t := closure half \ pt '' K')
  rw [he'] at hb'
  have hi : BijOn (diskChart w' (hs' (interior_subset hw')))
      (closure half \ pt '' K') (pt '' diskOutside L') :=
    Set.BijOn.symm (f := rootChart w' (hs' (interior_subset hw')))
      (g := diskChart w' (hs' (interior_subset hw')))
      ⟨fun z _ => (rootChart w' (hs' (interior_subset hw'))).apply_symm_apply z,
       fun z _ => (rootChart w' (hs' (interior_subset hw'))).symm_apply_apply z⟩ hb'
  exact hi.comp ((cap_bij M Hh Hk hc hs hc' hs').comp hb)

theorem diskCompare_cont {w w' : ℂ} {K K' : Set ℂ} {L : Loop}
    {h k : HField} {φ : ℂ → ℂ} (M : S41.OutsideMatch h k K K' φ)
    (Hh : FineLengths h) (Hk : FineLengths k)
    (hc : IsCompact K) (hs : K ⊆ H) (hw : w ∈ interior K) (hw' : w' ∈ H)
    (hL : L.IsSimple) (hsub : L.trace ⊆ pt '' points pWin) (h0 : S08.surroundsZero L)
    (hfr : rootH w '' flat L.trace = frontier K) :
    ContinuousOn (diskCompare w w' (hs (interior_subset hw)) hw' φ) (pt '' diskOutside L) := by
  apply (diskChart w' hw').continuous.comp_continuousOn
  apply (cap_continuous M Hh Hk hc hs).comp (rootChart w _).continuous.continuousOn
  rw [← rootChart_outside hc hs hw hL hsub h0 hfr]
  exact mapsTo_preimage _ _

theorem plane_bij_of_sphere {A B : Set ℂ} {F : SphereMap}
    (hF : BijOn F (pt '' A) (pt '' B)) :
    BijOn (localCoord F) A B ∧ ∀ z ∈ A, pt (localCoord F z) = F (pt z) := by
  have he : ∀ z ∈ A, pt (localCoord F z) = F (pt z) := by
    intro z hz
    obtain ⟨v, _, hv⟩ := hF.mapsTo (mem_image_of_mem pt hz)
    change pt (value (F (pt z))) = F (pt z)
    rw [← hv]
    rfl
  refine ⟨⟨?_, ?_, ?_⟩, he⟩
  · intro z hz
    obtain ⟨v, hv, hvz⟩ := hF.mapsTo (mem_image_of_mem pt hz)
    exact (OnePoint.coe_injective (hvz.trans (he z hz).symm)) ▸ hv
  · intro z hz v hv hev
    apply OnePoint.coe_injective
    apply hF.injOn (mem_image_of_mem pt hz) (mem_image_of_mem pt hv)
    rw [← he z hz, ← he v hv, hev]
  · intro v hv
    obtain ⟨_, ⟨z, hz, rfl⟩, hev⟩ := hF.surjOn (mem_image_of_mem pt hv)
    exact ⟨z, hz, OnePoint.coe_injective ((he z hz).trans hev)⟩

theorem plane_cont_of_sphere {A B : Set ℂ} {F : SphereMap}
    (hF : MapsTo F (pt '' A) (pt '' B)) (hc : ContinuousOn F (pt '' A)) :
    ContinuousOn (localCoord F) A := by
  intro z hz
  apply (S16C7.value_cont ?_).comp_continuousWithinAt
    ((hc (pt z) (mem_image_of_mem pt hz)).comp OnePoint.continuous_coe.continuousWithinAt
      (mapsTo_image pt A))
  obtain ⟨v, _, hv⟩ := hF (mem_image_of_mem pt hz)
  change F (pt z) ≠ pole
  rw [← hv]
  exact OnePoint.coe_ne_infty v

end CriticalFK.P612
