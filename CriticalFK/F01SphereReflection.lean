import CriticalFK.F01SphereCircleRemoval
import CriticalFK.F01DoubledTopology

/-! Schwarz reflection for a spherical transition map between doubled cells. -/
noncomputable section
open Set Metric Filter Topology
open IGBlueprint (Sph pt pole value)
open IGBlueprint.Lib.N74_1Collar (rf norm_rf differentiableAt_rf_comp)
open QLE.StatementC

namespace CriticalFK.F01

theorem value_circleMirror (x : Sph) : value (circleMirror x) = rf (value x) := by
  induction x using OnePoint.rec with
  | infty =>
    change value (circleMirror pole) = rf (value pole)
    rw [circleMirror_pole]
    simp [value, pt, pole, rf]
  | coe z =>
    change value (circleMirror (pt z)) = rf z
    by_cases hz : z = 0
    · subst z
      rw [circleMirror_zero]
      simp [value, pole, rf]
    · rw [circleMirror_pt hz]
      rfl

theorem holomorphic_spherical_reflection {U : Set Sph} (hU : IsOpen U)
    (hmirror : MapsTo circleMirror U U) {f : Sph → Sph}
    (hc : ContinuousOn f U) (hi : InjOn f U)
    (href : ∀ x ∈ U, f (circleMirror x) = circleMirror (f x))
    (hinner : MapsTo f (U ∩ sphereDisk) sphereDisk)
    (hd : ∀ z : ℂ, pt z ∈ U → ‖z‖ < 1 →
      DifferentiableAt ℂ (fun w => value (f (pt w))) z) :
    ∀ p ∈ U, HolomorphicAt f p := by
  apply holomorphic_sphere_of_off_circle hU hc hi
  intro z hzU hzn hfin
  rcases lt_or_gt_of_ne hzn with hz | hz
  · exact hd z hzU hz
  · have hz0 : z ≠ 0 := by intro he; subst z; norm_num at hz
    have hrU : pt (rf z) ∈ U := by rw [← circleMirror_pt hz0]; exact hmirror hzU
    have hrlt : ‖rf z‖ < 1 := by
      rw [norm_rf]
      exact (inv_lt_one₀ (norm_pos_iff.mpr hz0)).mpr hz
    have hrD := hinner ⟨hrU, mem_image_of_mem pt (mem_ball_zero_iff.mpr hrlt)⟩
    have hrfin : f (pt (rf z)) ≠ pole := fun he =>
      sphereClosedDisk_not_pole (he ▸ sphereDisk_subset_closedDisk hrD)
    have hzero : value (f (pt (rf z))) ≠ 0 := by
      intro he
      have he0 : f (pt (rf z)) = pt 0 :=
        (MoT.S16C7.pt_value hrfin).symm.trans (congrArg pt he)
      have heq := href (pt z) hzU
      rw [circleMirror_pt hz0, he0] at heq
      have hh := congrArg circleMirror heq
      rw [circleMirror_zero, circleMirror_involutive (f (pt z))] at hh
      exact hfin hh.symm
    have hder := differentiableAt_rf_comp hz0 (hd (rf z) hrU hrlt) hzero
    apply hder.congr_of_eventuallyEq
    have hnear : ∀ᶠ w in 𝓝 z, pt w ∈ U :=
      OnePoint.continuous_coe.continuousAt (hU.mem_nhds hzU)
    filter_upwards [hnear, eventually_ne_nhds hz0] with w hw hw0
    have heq := href (pt w) hw
    rw [circleMirror_pt hw0] at heq
    have hh := congrArg circleMirror heq
    rw [circleMirror_involutive (f (pt w))] at hh
    exact (congrArg value hh.symm).trans (value_circleMirror _)

end CriticalFK.F01
