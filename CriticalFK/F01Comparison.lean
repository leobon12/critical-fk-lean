import CriticalFK.F01EdgeChart
import CriticalFK.F01SphereRemovability
import IGBlueprint.Lib.N79_1RingUnique

/-! Conformal comparison and Möbius uniqueness for the triangle quotient. -/

noncomputable section
open Set Filter Topology
open IGBlueprint (Sph pt pole value)
open QLE.StatementC

namespace CriticalFK.F01
namespace SidePairing
variable {n : ℕ} (P : SidePairing n)

theorem comparison_differentiable (f g : P.Space ≃ₜ Sph)
    (hf : P.IsUniformization f) (hg : P.IsUniformization g) {z : ℂ}
    (hx : f.symm (pt z) ∉ P.vertices) (hfin : g (f.symm (pt z)) ≠ pole) :
    DifferentiableAt ℂ (fun w => value (g (f.symm (pt w)))) z := by
  obtain ⟨e, he, hxE⟩ := exists_flatChart P ⟨f⟩ (f.symm (pt z)) hx
  let U : Set ℂ :=
    (e.target ∩ (fun w => f (e.symm w)) ⁻¹' ({pole} : Set Sph)ᶜ) ∩
    (e.target ∩ (fun w => g (e.symm w)) ⁻¹' ({pole} : Set Sph)ᶜ)
  have hU : IsOpen U :=
    ((f.continuous.comp_continuousOn e.continuousOn_symm).isOpen_inter_preimage
      e.open_target isClosed_singleton.isOpen_compl).inter
    ((g.continuous.comp_continuousOn e.continuousOn_symm).isOpen_inter_preimage
      e.open_target isClosed_singleton.isOpen_compl)
  let F : ℂ → ℂ := fun w => value (f (e.symm w))
  let G : ℂ → ℂ := fun w => value (g (e.symm w))
  have hFd : DifferentiableOn ℂ F U := by
    intro w hw
    have hn : f (e.symm w) ≠ pole := hw.1.2
    have h := hf e he w hw.1.1
    simp only [coordNear, if_neg hn] at h
    exact h.differentiableWithinAt
  have hGd : DifferentiableOn ℂ G U := by
    intro w hw
    have hn : g (e.symm w) ≠ pole := hw.2.2
    have h := hg e he w hw.2.1
    simp only [coordNear, if_neg hn] at h
    exact h.differentiableWithinAt
  have hFi : InjOn F U := by
    intro w hw v hv h
    apply e.symm.injOn hw.1.1 hv.1.1
    apply f.injective
    have hfw : f (e.symm w) ≠ pole := hw.1.2
    have hfv : f (e.symm v) ≠ pole := hv.1.2
    exact (MoT.S16C7.pt_value hfw).symm.trans
      ((congrArg pt h).trans (MoT.S16C7.pt_value hfv))
  have hw0 : e (f.symm (pt z)) ∈ U := by
    refine ⟨⟨e.map_source hxE, ?_⟩, ⟨e.map_source hxE, ?_⟩⟩
    · change f (e.symm (e (f.symm (pt z)))) ≠ pole
      rw [e.left_inv hxE, f.apply_symm_apply]
      exact OnePoint.coe_ne_infty z
    · change g (e.symm (e (f.symm (pt z)))) ≠ pole
      rwa [e.left_inv hxE]
  have hF0 : F (e (f.symm (pt z))) = z := by
    change value (f (e.symm (e (f.symm (pt z))))) = z
    rw [e.left_inv hxE, f.apply_symm_apply]
    rfl
  have hzV : z ∈ F '' U := ⟨_, hw0, hF0⟩
  have hV : IsOpen (F '' U) :=
    IGBlueprint.Lib.N79_1Ring.isOpen_image_of_injOn hU hFd hFi hU Subset.rfl
  have hdInv := IGBlueprint.Lib.N79_1Ring.differentiableOn_invFunOn hU hFd hFi
  have hdcomp : DifferentiableOn ℂ (fun w => G (Function.invFunOn F U w)) (F '' U) :=
    hGd.comp hdInv (fun w hw => Function.invFunOn_mem hw)
  refine (hdcomp.differentiableAt (hV.mem_nhds hzV)).congr_of_eventuallyEq ?_
  filter_upwards [hV.mem_nhds hzV] with w hw
  obtain ⟨v, hv, rfl⟩ := hw
  rw [hFi.leftInvOn_invFunOn hv]
  have hfv : f (e.symm v) ≠ pole := hv.1.2
  have hp : pt (F v) = f (e.symm v) := MoT.S16C7.pt_value hfv
  rw [hp, f.symm_apply_apply]

end SidePairing

theorem unique_up_to_mobius {n : ℕ} (P : SidePairing n)
    (f g : P.Space ≃ₜ Sph)
    (hf : P.IsUniformization f) (hg : P.IsUniformization g) :
    QLE.StatementC.IsMobius (fun z => g (f.symm z)) := by
  let K : Set Sph := insert pole (insert (f (g.symm pole)) (f '' P.vertices))
  have hK : K.Finite := ((P.vertices_finite.image f).insert _).insert _
  apply mobius_of_holomorphic_off_finite_sphere hK (f.symm.trans g)
  intro p hp
  have hp' : p ≠ pole ∧ p ≠ f (g.symm pole) ∧ p ∉ f '' P.vertices := by
    simpa only [K, mem_insert_iff, not_or] using hp
  obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.mp hp'.1
  subst p
  have hx : f.symm (pt z) ∉ P.vertices := by
    intro h
    exact hp'.2.2 ⟨_, h, f.apply_symm_apply _⟩
  have hfin : g (f.symm (pt z)) ≠ pole := by
    intro h
    apply hp'.2.1
    have he : f.symm (pt z) = g.symm pole := by
      rw [← h, g.symm_apply_apply]
    rw [← he, f.apply_symm_apply]
    rfl
  apply (QLE.StatementC.Check.holomorphicAt_finite hfin).mpr
  exact P.comparison_differentiable f g hf hg hx hfin

end CriticalFK.F01
