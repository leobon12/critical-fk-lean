import CriticalFK.P38ConformalMeasurable

/-! The sphere chart and its inverse on the random subdomains. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open SupercriticalConformalCovariance
open scoped Classical

namespace CriticalFK.P38

theorem conformalPullWindow_uniformization {U V : Window}
    (hU : Bornology.IsBounded (points U)) (f : ST3.Sphere ≃ₜ ST3.Sphere)
    (hf : IsUniformization f (onSphere U) (onSphere V))
    {W : Window} (hWV : W ≤ V) (hW : S43.BoundedDisk W) :
    IsUniformization f
      (onSphere (conformalPullWindow (conformal_localCoord hf) W)) (onSphere W) := by
  have hD := conformalPullWindow_boundedDisk hU (conformal_localCoord hf) hWV hW
  have hDreg := hD.1.choose_spec.2.1
  have hWreg := hW.1.choose_spec.2.1
  refine ⟨hDreg, hWreg, ?_, f.continuous.continuousOn, ?_⟩
  · rw [conformalPullWindow_sphere f hf hWV]
    refine ⟨fun _ hp => hp, f.injective.injOn, ?_⟩
    intro p hp
    exact ⟨f.symm p, by simpa using hp, f.apply_symm_apply p⟩
  · intro z hz hp
    exact hf.2.2.2.2 z (image_mono (conformalPullWindow_le _ _) hz) hp

theorem localCoord_symm_eq_invFunOn {U V : Window}
    (f : ST3.Sphere ≃ₜ ST3.Sphere)
    (hf : IsUniformization f (onSphere U) (onSphere V))
    {w : ℂ} (hw : w ∈ points V) :
    localCoord f.symm w = Function.invFunOn (localCoord f) (points U) w := by
  have hc := conformal_localCoord hf
  obtain ⟨z, hz, he⟩ := hc.2.surjOn hw
  have he' : f (pt z) = pt w := (localCoord_lift hf hz).trans (congrArg pt he)
  have hleft := hc.2.injOn.leftInvOn_invFunOn hz
  rw [he] at hleft
  change Function.invFunOn (localCoord f) (points U) w = z at hleft
  rw [hleft]
  change value (f.symm (pt w)) = z
  rw [← he', f.symm_apply_apply]
  rfl

theorem uniformization_symm {U V : Window}
    (f : ST3.Sphere ≃ₜ ST3.Sphere)
    (hf : IsUniformization f (onSphere U) (onSphere V)) :
    IsUniformization f.symm (onSphere V) (onSphere U) := by
  refine ⟨hf.2.1, hf.1, ?_, f.symm.continuous.continuousOn, ?_⟩
  · refine ⟨?_, f.symm.injective.injOn, ?_⟩
    · intro p hp
      obtain ⟨q, hq, he⟩ := hf.2.2.1.surjOn hp
      rw [← he, f.symm_apply_apply]
      exact hq
    · intro p hp
      exact ⟨f p, hf.2.2.1.mapsTo hp, f.symm_apply_apply p⟩
  · rintro w ⟨z, hz, he⟩ _
    have he' : z = w := OnePoint.coe_injective he
    subst z
    have hc := Reversal.inverse_conformal (conformal_localCoord hf)
    apply (hc.1.differentiableAt (V.isOpen.mem_nhds hz)).congr_of_eventuallyEq
    filter_upwards [V.isOpen.mem_nhds hz] with x hx
    exact localCoord_symm_eq_invFunOn f hf hx

#print axioms conformalPullWindow_uniformization
#print axioms uniformization_symm

end CriticalFK.P38
