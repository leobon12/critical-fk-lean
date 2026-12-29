import CriticalFK.F01SphereCoordinates
import CriticalFK.F01Removability
import CriticalFK.F01CircleReflection

/-! A continuous univalent spherical map holomorphic off the unit circle
extends holomorphically across the circle and all coordinate poles. -/
noncomputable section
open Set Metric Filter Topology
open IGBlueprint (Sph pt pole)
open QLE.StatementC

namespace CriticalFK.F01

theorem holomorphic_sphere_of_off_circle {U : Set Sph} (hU : IsOpen U) {f : Sph → Sph}
    (hc : ContinuousOn f U) (hi : InjOn f U)
    (hd : ∀ z : ℂ, pt z ∈ U → ‖z‖ ≠ 1 → f (pt z) ≠ pole →
      DifferentiableAt ℂ (fun w => IGBlueprint.value (f (pt w))) z) :
    ∀ p ∈ U, HolomorphicAt f p := by
  intro p hp
  let W := pointNear p ⁻¹' U
  have hW : IsOpen W := hU.preimage (pointNear_continuous p)
  have hfc : ContinuousOn (fun w => f (pointNear p w)) W :=
    hc.comp (pointNear_continuous p).continuousOn (mapsTo_preimage _ _)
  let V := W ∩ (fun w => chartSwitch (f p) (f (pointNear p w))) ⁻¹' ({pole} : Set Sph)ᶜ
  have hV : IsOpen V := ((chartSwitch (f p)).continuous.comp_continuousOn hfc).isOpen_inter_preimage
    hW isClosed_singleton.isOpen_compl
  have hv0 : coordNear p p ∈ V := by
    constructor
    · change pointNear p (coordNear p p) ∈ U
      rwa [pointNear_self]
    · change chartSwitch (f p) (f (pointNear p (coordNear p p))) ≠ pole
      rw [pointNear_self]
      exact chartSwitch_self_finite _
  let g : ℂ → ℂ := fun w => coordNear (f p) (f (pointNear p w))
  have hgc : ContinuousOn g V := by
    intro z hz
    have hcont := (((chartSwitch (f p)).continuous.comp_continuousOn hfc).mono inter_subset_left) z hz
    have hc' := (MoT.S16C7.value_cont hz.2).comp_continuousWithinAt
      (f := fun w => chartSwitch (f p) (f (pointNear p w))) hcont
    simpa only [g, V, coordNear_switch, Function.comp_def] using hc'
  let B : Set ℂ := {z | z ∈ V ∧ f (pointNear p z) = pole}
  have hB : B.Subsingleton := by
    intro z hz w hw
    exact pointNear_injective p (hi hz.1.1 hw.1.1 (hz.2.trans hw.2.symm))
  let K : Set ℂ := {0} ∪ B
  have hK : K.Finite := (finite_singleton 0).union hB.finite
  have hO : IsOpen (V \ sphere (0 : ℂ) 1) := hV.sdiff isClosed_sphere
  have hdiff : DifferentiableOn ℂ g (V \ sphere (0 : ℂ) 1) := by
    apply holomorphic_across_finite_of_continuous hK hO (hgc.mono sdiff_subset)
    intro z hz
    have hzV : z ∈ V := hz.1.1
    have hz0 : z ≠ 0 := fun he => hz.2 (Or.inl he)
    have hzn : ‖z‖ ≠ 1 := by simpa only [mem_sphere_zero_iff_norm] using hz.1.2
    have hfin : f (pointNear p z) ≠ pole := fun he => hz.2 (Or.inr ⟨hzV, he⟩)
    have hzU : pt (finitePointNear p z) ∈ U := by
      rw [← pointNear_finite p hz0]
      exact hzV.1
    have hfin' : f (pt (finitePointNear p z)) ≠ pole := by rwa [← pointNear_finite p hz0]
    exact (differentiable_coordNear_pointNear p (f p) hz0 hfin hzV.2
      (hd _ hzU (finitePointNear_norm_ne_one p hzn) hfin')).differentiableWithinAt
  exact (QLE.StatementC.Check.holomorphic_across_circle hV hgc hdiff).differentiableAt
    (hV.mem_nhds hv0)

end CriticalFK.F01
