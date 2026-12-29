import CriticalFK.P38ConformalWindows

/-! Bounded disk domains are preserved by the conformal changes of
coordinates used at vertices of the nesting tree. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open SupercriticalConformalCovariance
open scoped Classical

namespace CriticalFK.P38

theorem sphereUniformization_of_plane {U V : Window} {f : ℂ → ℂ}
    (hU : IsRegion (onSphere U)) (hf : IsConformalBijection f U V) :
    IsUniformization (atInfinity f) (onSphere U) (onSphere V) := by
  have him : (atInfinity f) '' onSphere U = onSphere V := by
    apply Subset.antisymm
    · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨f z, hf.2.mapsTo hz, rfl⟩
    · rintro _ ⟨w, hw, rfl⟩
      obtain ⟨z, hz, rfl⟩ := hf.2.surjOn hw
      exact ⟨pt z, ⟨z, hz, rfl⟩, rfl⟩
  have hcont : ContinuousOn (atInfinity f) (onSphere U) := by
    rintro _ ⟨z, hz, rfl⟩
    have hc := OnePoint.continuous_coe.continuousAt.comp
      (hf.1.continuousOn.continuousAt (U.isOpen.mem_nhds hz))
    have hh : ContinuousAt (atInfinity f) (pt z) := by
      change ContinuousAt (atInfinity f) ((z : ℂ) : OnePoint ℂ)
      rw [OnePoint.continuousAt_coe]
      exact hc
    exact hh.continuousWithinAt
  refine ⟨hU, ⟨P202.isOpen_onSphere V, ?_⟩, ?_, hcont, ?_⟩
  · rw [← him]
    exact hU.2.image _ hcont
  · refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨f z, hf.2.mapsTo hz, rfl⟩
    · rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ he
      exact congrArg pt (hf.2.injOn hz hw (OnePoint.coe_injective he))
    · rw [SurjOn, him]
  · rintro z ⟨w, hw, he⟩ _
    have he' : w = z := OnePoint.coe_injective he
    subst w
    exact hf.1.differentiableAt (U.isOpen.mem_nhds hw)

theorem boundedDisk_of_conformal {U V : Window} {f : ℂ → ℂ}
    (hU : Bornology.IsBounded (points U)) (hf : IsConformalBijection f U V)
    (hV : S43.BoundedDisk V) : S43.BoundedDisk U := by
  obtain ⟨φ, hφ⟩ := hV.1
  let D : Window := ⟨Metric.ball (0 : ℂ) 1, Metric.isOpen_ball⟩
  have hφ' : IsUniformization φ (onSphere D) (onSphere V) := hφ
  have hg := conformal_localCoord hφ'
  have hi := Reversal.inverse_conformal hf
  let g := Function.invFunOn f (points U)
  have hcomp : IsConformalBijection (g ∘ localCoord φ) D U :=
    ⟨hi.1.comp hg.1 hg.2.mapsTo, hi.2.comp hg.2⟩
  exact ⟨⟨atInfinity (g ∘ localCoord φ), sphereUniformization_of_plane
    (show IsRegion (onSphere D) from P202.isRegion_disc) hcomp⟩, hU⟩

theorem conformalPullWindow_boundedDisk {U V : Window} {f : ℂ → ℂ}
    (hU : Bornology.IsBounded (points U)) (hf : IsConformalBijection f U V)
    {W : Window} (hW : W ≤ V) (hw : S43.BoundedDisk W) :
    S43.BoundedDisk (conformalPullWindow hf W) :=
  boundedDisk_of_conformal (hU.subset (conformalPullWindow_le hf W))
    (conformalPullWindow_bijection hf hW) hw

#print axioms sphereUniformization_of_plane
#print axioms conformalPullWindow_boundedDisk

end CriticalFK.P38
