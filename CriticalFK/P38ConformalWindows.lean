import CriticalFK.P38ConformalIndices
import InteractingSLE.GFF.LocalSets.GreenBound

/-! Measurable pullback of varying windows and compatibility of field
restriction with conformal pullback. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal
open scoped Classical

namespace CriticalFK.P38

def conformalPullWindow {U V : Window} {f : ℂ → ℂ}
    (hf : IsConformalBijection f U V) (W : Window) : Window :=
  ⟨points U ∩ f ⁻¹' points W,
    hf.1.continuousOn.isOpen_inter_preimage U.isOpen W.isOpen⟩

theorem conformalPullWindow_le {U V : Window} {f : ℂ → ℂ}
    (hf : IsConformalBijection f U V) (W : Window) : conformalPullWindow hf W ≤ U :=
  inter_subset_left

theorem measurable_conformalPullWindow {U V : Window} {f : ℂ → ℂ}
    (hf : IsConformalBijection f U V) : Measurable (conformalPullWindow hf) := by
  apply P201.meas_win_iff
  intro n
  have he : {W : Window | (P201.bl n : Set ℂ) ⊆ points (conformalPullWindow hf W)} =
      {W : Window | (P201.bl n : Set ℂ) ⊆ points U} ∩
      {W : Window | f '' (points U ∩ P201.bl n) ⊆ points W} := by
    ext W
    change (_ ⊆ points U ∩ f ⁻¹' points W) ↔ _ ∧ _
    constructor
    · intro h
      exact ⟨fun z hz => (h hz).1, by rintro _ ⟨z, hz, rfl⟩; exact (h hz.2).2⟩
    · rintro ⟨hU, hW⟩ z hz
      exact ⟨hU hz, hW ⟨z, ⟨hU hz, hz⟩, rfl⟩⟩
  rw [he]
  exact (MeasurableSet.const _).inter (P201.meas_sub
    (P25.Disc.isOpen_image (U.isOpen.inter (P201.bl n).isOpen)
      (hf.1.mono inter_subset_left) (hf.2.injOn.mono inter_subset_left)))

theorem conformalPullWindow_image {U V : Window} {f : ℂ → ℂ}
    (hf : IsConformalBijection f U V) {W : Window} (hW : W ≤ V) :
    f '' points (conformalPullWindow hf W) = points W := by
  change f '' (points U ∩ f ⁻¹' points W) = _
  rw [image_inter_preimage, show f '' points U = points V from hf.2.image_eq]
  exact inter_eq_right.2 hW

theorem conformalPullWindow_bijection {U V : Window} {f : ℂ → ℂ}
    (hf : IsConformalBijection f U V) {W : Window} (hW : W ≤ V) :
    IsConformalBijection f (conformalPullWindow hf W) W := by
  refine ⟨hf.1.mono (conformalPullWindow_le hf W), ?_⟩
  change BijOn f (points (conformalPullWindow hf W)) (points W)
  rw [← conformalPullWindow_image hf hW]
  exact (hf.2.injOn.mono (conformalPullWindow_le hf W)).bijOn_image

theorem conformalPullWindow_sphere {U V : Window}
    (f : ST3.Sphere ≃ₜ ST3.Sphere)
    (hf : IsUniformization f (onSphere U) (onSphere V))
    {W : Window} (hW : W ≤ V) :
    onSphere (conformalPullWindow (conformal_localCoord hf) W) = f ⁻¹' onSphere W := by
  apply Subset.antisymm
  · rintro _ ⟨z, ⟨hz, hzw⟩, rfl⟩
    change f (pt z) ∈ onSphere W
    rw [localCoord_lift hf hz]
    exact ⟨localCoord f z, hzw, rfl⟩
  · intro p hp
    have hpV : f p ∈ onSphere V := image_mono hW hp
    obtain ⟨q, ⟨z, hz, rfl⟩, he⟩ := hf.2.2.1.surjOn hpV
    have he' : pt z = p := f.injective he
    subst p
    refine ⟨z, ⟨hz, ?_⟩, rfl⟩
    rw [mem_preimage, localCoord_lift hf hz] at hp
    obtain ⟨w, hw, hew⟩ := hp
    change localCoord f z ∈ points W
    exact OnePoint.coe_injective hew ▸ hw

theorem restrict_distPullback {U V D E : Window} {f : ℂ → ℂ}
    (hf : IsConformalBijection f U V) (hg : IsConformalBijection f D E)
    (hDU : D ≤ U) (hEV : E ≤ V) (k : Fld V) :
    restrictField D (distPullback hf k) = distPullback hg (restrictField E k) := by
  apply Lib.N25_2.fld_ext
  intro φ
  rw [Lib.N2_3R.restrictField_apply hDU, distPullback_apply, distPullback_apply,
    Lib.N2_3R.restrictField_apply hEV]
  apply congrArg k
  apply DFunLike.coe_injective
  rw [Lib.N2_3.coe_asTest (confPushTest hg φ) ((confPushTest hg φ).tsupport_subset.trans hEV)]
  exact (InteractingSLE.GFF.coe_confPushTest_restrict hf hg hDU (asTest U φ) φ
    (Lib.N2_3.coe_asTest φ (φ.tsupport_subset.trans hDU)).symm).symm

#print axioms measurable_conformalPullWindow
#print axioms conformalPullWindow_sphere
#print axioms restrict_distPullback

end CriticalFK.P38
