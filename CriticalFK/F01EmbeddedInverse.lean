import CriticalFK.F01EmbeddedRiemann
import IGBlueprint.Lib.N79_1RingUnique
import MoT.S08GC

/-! The inverse Carathéodory chart on an embedded closed disk. -/

noncomputable section
open Set Metric Topology

namespace CriticalFK.F01

theorem exists_inverse_disk_map_for_embedding {v : ℂ → ℂ}
    (hvc : ContinuousOn v (closedBall 0 1)) (hvi : InjOn v (closedBall 0 1))
    {p : ℂ} (hp : p ∈ v '' ball (0 : ℂ) 1) :
    ∃ ψ : ℂ → ℂ, ContinuousOn ψ (v '' closedBall (0 : ℂ) 1) ∧
      BijOn ψ (v '' closedBall (0 : ℂ) 1) (closedBall 0 1) ∧
      DifferentiableOn ℂ ψ (v '' ball (0 : ℂ) 1) ∧
      BijOn ψ (v '' ball (0 : ℂ) 1) (ball 0 1) ∧ ψ p = 0 := by
  obtain ⟨φ, hφc, hφi, hφd, hφ0, hφB, hφK⟩ := exists_disk_map_for_embedding hvc hvi hp
  let ψ : ℂ → ℂ := Function.invFunOn φ (closedBall 0 1)
  have hleft {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) : ψ (φ z) = z :=
    hφi.leftInvOn_invFunOn hz
  have hψc : ContinuousOn ψ (v '' closedBall (0 : ℂ) 1) := by
    rw [← hφK]
    exact MoT.S08G.continuousOn_invFunOn (isCompact_closedBall 0 1) hφc hφi
  have hψi : InjOn ψ (v '' closedBall (0 : ℂ) 1) := by
    rw [← hφK]
    exact Function.invFunOn_injOn_image φ (closedBall 0 1)
  have hψK : BijOn ψ (v '' closedBall (0 : ℂ) 1) (closedBall 0 1) := by
    refine ⟨?_, hψi, ?_⟩
    · intro z hz
      have hz' : z ∈ φ '' closedBall (0 : ℂ) 1 := by rwa [hφK]
      exact Function.invFunOn_mem hz'
    · intro z hz
      exact ⟨φ z, hφK ▸ mem_image_of_mem φ hz, hleft hz⟩
  have hψB : BijOn ψ (v '' ball (0 : ℂ) 1) (ball 0 1) := by
    refine ⟨?_, hψi.mono (image_mono ball_subset_closedBall), ?_⟩
    · intro z hz
      obtain ⟨w, hw, rfl⟩ := hφB.symm ▸ hz
      rwa [hleft (ball_subset_closedBall hw)]
    · intro z hz
      exact ⟨φ z, hφB ▸ mem_image_of_mem φ hz, hleft (ball_subset_closedBall hz)⟩
  have hψd : DifferentiableOn ℂ ψ (v '' ball (0 : ℂ) 1) := by
    rw [← hφB]
    apply (IGBlueprint.Lib.N79_1Ring.differentiableOn_invFunOn isOpen_ball hφd
      (hφi.mono ball_subset_closedBall)).congr
    rintro _ ⟨z, hz, rfl⟩
    rw [hleft (ball_subset_closedBall hz),
      (hφi.mono ball_subset_closedBall).leftInvOn_invFunOn hz]
  refine ⟨ψ, hψc, hψK, hψd, hψB, ?_⟩
  rw [← hφ0]
  exact hleft (mem_closedBall_self zero_le_one)

end CriticalFK.F01
