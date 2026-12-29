import CriticalFK.F01SphereConformal
import CriticalFK.F01Atlas

/-! Holomorphic transition maps survive projection of spherical cell charts. -/
noncomputable section
open Set Filter Topology
open IGBlueprint (Sph pt pole value)
open QLE.StatementC

namespace CriticalFK.F01

theorem projected_inverse (G : OpenPartialHomeomorph Sph Sph)
    (c : OpenPartialHomeomorph Sph ℂ) (M : Sph ≃ₜ Sph)
    (hcs : c.source = G.source) (hc : ∀ x, c x = value (M (G x)))
    (hfin : ∀ x ∈ G.source, M (G x) ≠ pole) {z : ℂ} (hz : z ∈ c.target) :
    G.symm (M.symm (pt z)) = c.symm z := by
  have hx : c.symm z ∈ G.source := hcs ▸ c.map_target hz
  have he : pt z = M (G (c.symm z)) := by
    calc
      pt z = pt (c (c.symm z)) := congrArg pt (c.right_inv hz).symm
      _ = M (G (c.symm z)) := by
        rw [hc]
        exact MoT.S16C7.pt_value (hfin _ hx)
  rw [he, M.symm_apply_apply, G.left_inv hx]

theorem projected_transition_holomorphic
    (G H : OpenPartialHomeomorph Sph Sph)
    (c d : OpenPartialHomeomorph Sph ℂ) (M N : Sph ≃ₜ Sph)
    (hM : IsMobius M) (hN : IsMobius N)
    (hcs : c.source = G.source) (hds : d.source = H.source)
    (hc : ∀ x, c x = value (M (G x))) (hd : ∀ x, d x = value (N (H x)))
    (hGfin : ∀ x ∈ G.source, M (G x) ≠ pole)
    (hHfin : ∀ x ∈ H.source, N (H x) ≠ pole)
    (hh : ∀ z ∈ G.target ∩ G.symm ⁻¹' H.source,
      HolomorphicAt (fun w => H (G.symm w)) z) :
    DifferentiableOn ℂ (fun z => d (c.symm z)) (overlap c d) := by
  let U := G.target ∩ G.symm ⁻¹' H.source
  have hU : IsOpen U := G.continuousOn_symm.isOpen_inter_preimage G.open_target H.open_source
  have hT : ContinuousOn (fun z => H (G.symm z)) U :=
    H.continuousOn.comp (G.continuousOn_symm.mono inter_subset_left) (fun _ hz => hz.2)
  intro z hz
  have hxG : c.symm z ∈ G.source := hcs ▸ c.map_target hz.1
  have hxH : c.symm z ∈ H.source := hds ▸ hz.2
  have hzU : G (c.symm z) ∈ U :=
    ⟨G.map_source hxG, by change G.symm (G (c.symm z)) ∈ H.source; rwa [G.left_inv hxG]⟩
  have he : M.symm (pt z) = G (c.symm z) := by
    have hpt : pt z = M (G (c.symm z)) := by
      calc
        pt z = pt (c (c.symm z)) := congrArg pt (c.right_inv hz.1).symm
        _ = M (G (c.symm z)) := by
          rw [hc]
          exact MoT.S16C7.pt_value (hGfin _ hxG)
    rw [hpt, M.symm_apply_apply]
  have hfin : N (H (G.symm (G (c.symm z)))) ≠ pole := by
    rw [G.left_inv hxG]
    exact hHfin _ hxH
  have hder := differentiable_mobius_coordinates (hT.continuousAt (hU.mem_nhds hzU))
    (hh _ hzU) M N hM hN he hfin
  apply DifferentiableAt.differentiableWithinAt
  apply hder.congr_of_eventuallyEq
  filter_upwards [c.open_target.mem_nhds hz.1] with w hw
  rw [projected_inverse G c M hcs hc hGfin hw, hd]

end CriticalFK.F01
