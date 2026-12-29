import CriticalFK.F01ExteriorExhaustion

/-! Two overlapping holomorphic charts supply the initial disk and its exhaustion. -/

noncomputable section
open Set Metric Topology
open IGBlueprint (Sph)

namespace CriticalFK.F01
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

theorem exists_outside_disk_chart (c : OpenPartialHomeomorph X ℂ)
    (hct : c.target = ball 0 1) : ∃ q : X, q ∉ c.source := by
  classical
  by_contra hn
  have hs : c.source = univ := eq_univ_iff_forall.mpr (by simpa only [not_exists, not_not] using hn)
  have hK : IsCompact c.target := by
    rw [← c.image_source_eq_target]
    exact (hs ▸ isCompact_univ).image_of_continuousOn c.continuousOn
  have h1 : (1 : ℂ) ∈ closure c.target := by
    rw [hct, closure_ball _ one_ne_zero, mem_closedBall_zero_iff, norm_one]
  rw [hK.isClosed.closure_eq, hct, mem_ball_zero_iff, norm_one] at h1
  exact lt_irrefl _ h1

theorem exists_radius_closedExterior_subset (c : OpenPartialHomeomorph X ℂ)
    (hct : c.target = ball 0 1) {V : Set X} (hV : IsOpen V)
    (hcover : c.source ∪ V = univ) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ chartClosedExterior c r ⊆ V := by
  classical
  have hsub : Vᶜ ⊆ c.source := by
    intro x hx
    have hx' : x ∈ c.source ∪ V := hcover.symm ▸ mem_univ x
    exact hx'.resolve_right hx
  by_cases hne : (Vᶜ).Nonempty
  · have hK : IsCompact Vᶜ := hV.isClosed_compl.isCompact
    obtain ⟨x, hx, hmax⟩ := hK.exists_isMaxOn hne (c.continuousOn.mono hsub).norm
    have hcx : ‖c x‖ < 1 := mem_ball_zero_iff.mp (hct ▸ c.map_source (hsub hx))
    let r := (‖c x‖ + 1) / 2
    have hr : 0 < r := by dsimp [r]; positivity
    have hr1 : r < 1 := by dsimp [r]; linarith
    refine ⟨r, hr, hr1, ?_⟩
    intro y hy
    by_contra hyv
    have hyle : ‖c y‖ ≤ ‖c x‖ := hmax hyv
    have hyr := (mem_chartClosedExterior_of_source c (hsub hyv)).mp hy
    dsimp [r] at hyr
    linarith
  · refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
    intro x _
    by_contra hx
    exact hne ⟨x, hx⟩

namespace SidePairing
variable {n : ℕ} (P : SidePairing n)

theorem two_charts_exterior_exhaustion (S : P.Space ≃ₜ Sph)
    (c d : OpenPartialHomeomorph P.Space ℂ)
    (hc : P.IsHolomorphicChart c) (hd : P.IsHolomorphicChart d)
    (hct : c.target = ball 0 1) (hcover : c.source ∪ d.source = univ) :
    ∃ (r : ℝ) (q : P.Space) (G : ℕ → P.Space → ℂ),
      0 < r ∧ r < 1 ∧ q ∉ c.source ∧
      ∀ m, P.ExteriorDiskMap c (exteriorRadius r m) q (G m) := by
  obtain ⟨q, hq⟩ := exists_outside_disk_chart c hct
  obtain ⟨r, hr, hr1, hsub⟩ := exists_radius_closedExterior_subset c hct d.open_source hcover
  obtain ⟨G₀, hG₀⟩ := P.exists_exteriorDiskMap_of_chart S c d hct hd hr hr1 hsub q
    (chartExterior_contains_outside c r hq)
  obtain ⟨G, hG⟩ := P.exists_exterior_exhaustion S hc hct hr hr1 hq hG₀
  exact ⟨r, q, G, hr, hr1, hq, hG⟩

end SidePairing
end CriticalFK.F01
