import CriticalFK.F01ExhaustionChart
import CriticalFK.F01PointChartCompletion

/-! Uniformization of a triangle sphere covered by two holomorphic charts,
one of which has disk target. No uniformization of either exterior is assumed. -/

noncomputable section
open Set Metric
open IGBlueprint (Sph)

namespace CriticalFK.F01.SidePairing
variable {n : ℕ} (P : SidePairing n)

theorem exists_uniformization_of_two_charts (S : P.Space ≃ₜ Sph)
    (c d : OpenPartialHomeomorph P.Space ℂ)
    (hc : P.IsHolomorphicChart c) (hd : P.IsHolomorphicChart d)
    (hct : c.target = ball 0 1) (hcover : c.source ∪ d.source = univ) :
    ∃ f : P.Space ≃ₜ Sph, P.IsUniformization f := by
  obtain ⟨q, ⟨E⟩⟩ := P.two_charts_diskExhaustion S c d hc hd hct hcover
  obtain ⟨a, ha, has⟩ := E.exists_global_chart S
  have h0 : (0 : ℂ) ∈ c.target := hct ▸ mem_ball_self one_pos
  exact P.exists_uniformization_of_complement_chart S (c.symm 0) c a hc ha
    one_pos (c.map_target h0) (c.right_inv h0) hct has

end CriticalFK.F01.SidePairing
