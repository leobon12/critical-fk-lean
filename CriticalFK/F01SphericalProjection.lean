import CriticalFK.F01DoubledComplement
import CriticalFK.F01Postcompose

/-! Projecting a spherical cell coordinate into the plane, with explicit
target and its simple connectivity. -/
noncomputable section
open Set Metric Topology
open IGBlueprint (Sph pt pole value)

namespace CriticalFK.F01

theorem exists_projected_spherical_chart {U : Set Sph} (hU : IsOpen U) {G : Sph → Sph}
    (hc : ContinuousOn G U) (hi : InjOn G U) (M : Sph ≃ₜ Sph)
    (hfin : ∀ x ∈ U, M (G x) ≠ pole) :
    ∃ c : OpenPartialHomeomorph Sph ℂ, c.source = U ∧
      c.target = pt ⁻¹' (M '' (G '' U)) ∧ ∀ x, c x = value (M (G x)) := by
  let f : Sph → ℂ := fun x => value (M (G x))
  have hfc : ContinuousOn f U := by
    intro x hx
    exact (MoT.S16C7.value_cont (hfin x hx)).comp_continuousWithinAt
      (f := fun y => M (G y)) ((M.continuous.comp_continuousOn hc) x hx)
  have hfi : InjOn f U := by
    intro x hx y hy he
    apply hi hx hy
    apply M.injective
    exact (MoT.S16C7.pt_value (hfin x hx)).symm.trans
      ((congrArg pt he).trans (MoT.S16C7.pt_value (hfin y hy)))
  refine ⟨sphericalChart hU hfc hfi, rfl, ?_, fun _ => rfl⟩
  change f '' U = pt ⁻¹' (M '' (G '' U))
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨G x, ⟨x, hx, rfl⟩, (MoT.S16C7.pt_value (hfin x hx)).symm⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, he⟩
    refine ⟨x, hx, ?_⟩
    change value (M (G x)) = z
    rw [he]
    rfl

theorem project_spherical_complement {U F : Set Sph} (hU : IsOpen U) (hUc : IsConnected U)
    {G : Sph → Sph} (hc : ContinuousOn G U) (hi : InjOn G U)
    (hF : IsClosed F) (hFc : IsConnected F) (hFn : F.Nontrivial) (him : G '' U = Fᶜ) :
    ∃ (M : Sph ≃ₜ Sph) (c : OpenPartialHomeomorph Sph ℂ),
      QLE.StatementC.IsMobius M ∧ c.source = U ∧
      (∀ x, c x = value (M (G x))) ∧
      (∀ x ∈ U, M (G x) ≠ pole) ∧
      IsConnected c.target ∧ IsSimplyConnected c.target ∧ c.target ≠ univ := by
  obtain ⟨p, hp, q, hq, hpq⟩ := hFn
  obtain ⟨M, hM, hMq⟩ := exists_mobius_to_pole q
  have hfin : ∀ x ∈ U, M (G x) ≠ pole := by
    intro x hx he
    have hG : G x ∉ F := by
      have hG' : G x ∈ G '' U := mem_image_of_mem G hx
      rw [him] at hG'
      exact hG'
    exact hG (M.injective (he.trans hMq.symm) ▸ hq)
  obtain ⟨c, hcs, hct, hca⟩ := exists_projected_spherical_chart hU hc hi M hfin
  have hcomp : M '' (G '' U) = (M '' F)ᶜ := by rw [him, M.image_compl]
  have hpc : pole ∉ M '' (G '' U) := by
    rintro ⟨_, ⟨x, hx, rfl⟩, he⟩
    exact hfin x hx he
  have hconn := connected_complement_plane (M.isClosedMap F hF)
    (hFc.image M M.continuous.continuousOn)
    ((hUc.image G hc).image M M.continuous.continuousOn) hcomp hpc
  have hpfin : M p ≠ pole := fun he => hpq (M.injective (he.trans hMq.symm))
  have hz : value (M p) ∉ c.target := by
    rw [hct]
    change pt (value (M p)) ∉ M '' (G '' U)
    rw [MoT.S16C7.pt_value hpfin, hcomp]
    exact fun h => h (mem_image_of_mem M hp)
  refine ⟨M, c, hM, hcs, hca, hfin, hct ▸ hconn.1, hct ▸ hconn.2, ?_⟩
  intro he
  exact hz (he.symm ▸ mem_univ _)

end CriticalFK.F01
