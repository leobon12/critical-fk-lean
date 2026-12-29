import CriticalFK.F02ContinuationCollar

/-! An indented-disc continuation assembled from a sector at 1 and analytic
continuation at the remaining points of the unit circle. -/
noncomputable section
open Complex Set Metric Filter
open scoped Topology
namespace CriticalFK.F02

theorem exists_delta_continuation {f g : ℂ → ℂ} {θ δ : ℝ}
    (hθ : 0 < θ) (hθ' : θ < Real.pi/2) (hδ : 0 < δ)
    (hf : DifferentiableOn ℂ f (ball 0 1))
    (hcircle : ∀ x : ℂ, ‖x‖ = 1 → x ≠ 1 → ∃ r : ℝ, 0 < r ∧ ∃ h : ℂ → ℂ,
      DifferentiableOn ℂ h (ball x r) ∧ ∀ z ∈ ball x r, ‖z‖ < 1 → h z = f z)
    (hg : DifferentiableOn ℂ g {z | z ∈ deltaDomain 2 θ ∧ ‖1-z‖ < δ})
    (he : ∀ z : ℂ, ‖z‖ < 1 → ‖1-z‖ < δ → g z = f z) :
    ∃ R : ℝ, 1 < R ∧ R < 2 ∧ ∃ F : ℂ → ℂ,
      DifferentiableOn ℂ F (deltaDomain R θ) ∧ EqOn F f (ball 0 1) ∧
      ∀ z ∈ deltaDomain R θ, ‖1-z‖ < δ → F z = g z := by
  have hc : ∀ z : ℂ, ‖z‖ ≤ 1 → z ≠ 1 → z ∈ AnalyticPatch.unionDomain f := by
    intro z hz hz1
    rcases lt_or_eq_of_le hz with hz | hz
    · exact ⟨AnalyticPatch.interior hf, by simpa [AnalyticPatch.interior] using hz⟩
    · obtain ⟨r, hr, h, hh, heh⟩ := hcircle z hz hz1
      exact ⟨AnalyticPatch.boundary hz.le h hh heh, by simpa [AnalyticPatch.boundary] using hr⟩
  have hl : ∀ z ∈ deltaDomain 2 θ, ‖1-z‖ < δ → z ∈ AnalyticPatch.unionDomain f := fun z hz hd =>
    (AnalyticPatch.singular_mem_unionDomain hθ hθ' hg he hz hd).1
  obtain ⟨R, hR, hR2, hRU⟩ := exists_deltaDomain_subset
    AnalyticPatch.isOpen_unionDomain hδ hc hl
  refine ⟨R, hR, hR2, AnalyticPatch.glued f,
    AnalyticPatch.differentiableOn_glued.mono hRU, ?_, ?_⟩
  · intro z hz
    exact AnalyticPatch.glued_agrees ⟨AnalyticPatch.interior hf, hz⟩ (by simpa using hz)
  · intro z hz hd
    exact (AnalyticPatch.singular_mem_unionDomain hθ hθ' hg he
      ⟨hz.1.trans hR2, hz.2⟩ hd).2

end CriticalFK.F02
