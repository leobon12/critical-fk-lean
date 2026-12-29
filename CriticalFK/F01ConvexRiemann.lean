import CriticalFK.F01EmbeddedInverse
import Mathlib.Analysis.Convex.GaugeRescale

/-! Carathéodory maps for embedded closed convex cells. -/
noncomputable section
open Set Metric Topology Bornology

namespace CriticalFK.F01

theorem exists_inverse_disk_map_for_convex {C : Set ℂ}
    (hC : Convex ℝ C) (hne : (interior C).Nonempty) (hB : IsBounded C) (hcl : IsClosed C)
    {v : ℂ → ℂ} (hvc : ContinuousOn v C) (hvi : InjOn v C)
    {p : ℂ} (hp : p ∈ v '' interior C) :
    ∃ ψ : ℂ → ℂ, ContinuousOn ψ (v '' C) ∧ BijOn ψ (v '' C) (closedBall 0 1) ∧
      DifferentiableOn ℂ ψ (v '' interior C) ∧
      BijOn ψ (v '' interior C) (ball 0 1) ∧ ψ p = 0 := by
  obtain ⟨E, hEB, hEK, _⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hC hne hB
  rw [hcl.closure_eq] at hEK
  have hKB : E.symm '' closedBall (0 : ℂ) 1 = C := by
    rw [← hEK]
    exact E.toEquiv.symm_image_image C
  have hBB : E.symm '' ball (0 : ℂ) 1 = interior C := by
    rw [← hEB]
    exact E.toEquiv.symm_image_image (interior C)
  have hmap : MapsTo E.symm (closedBall (0 : ℂ) 1) C :=
    fun z hz => hKB ▸ mem_image_of_mem E.symm hz
  have hvc' : ContinuousOn (v ∘ E.symm) (closedBall (0 : ℂ) 1) :=
    hvc.comp E.symm.continuous.continuousOn hmap
  have hvi' : InjOn (v ∘ E.symm) (closedBall (0 : ℂ) 1) := hvi.comp E.symm.injective.injOn hmap
  have himK : (v ∘ E.symm) '' closedBall (0 : ℂ) 1 = v '' C := by rw [image_comp, hKB]
  have himB : (v ∘ E.symm) '' ball (0 : ℂ) 1 = v '' interior C := by rw [image_comp, hBB]
  obtain ⟨ψ, hc, hi, hd, hb, hz⟩ := exists_inverse_disk_map_for_embedding hvc' hvi'
    (show p ∈ (v ∘ E.symm) '' ball (0 : ℂ) 1 by rwa [himB])
  exact ⟨ψ, himK ▸ hc, himK ▸ hi, himB ▸ hd, himB ▸ hb, hz⟩

end CriticalFK.F01
