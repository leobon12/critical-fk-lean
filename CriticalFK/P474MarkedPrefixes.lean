import CriticalFK.P474ClockPrefixes

/-! Passing from Q13's geometric marks to the actual marked quantum disk. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P474
open S07

theorem clockPrefix_of_sameUntil {d : S05.MarkedD} {y' : ℂ}
    {g h : S05.Geometry} {s t : ℝ≥0}
    (hd : P112.Marks d) (he : P112.Marks (d.1, y'))
    (hg : P103.Tame g) (hh : P103.Tame h)
    (hend : EndpointRegular g) (hend' : EndpointRegular h)
    (hs : S44.SameUntil d.1.2 d.2 y' g h s t)
    (hy : S05.targetCollar (S05.targetComponent d g s) y') :
    ∃ φ, φ s = t ∧ ClockPrefix d (d.1, y') g h s φ := by
  obtain ⟨φ, hc, hm, h0, ht, hp⟩ := hs
  have htrace : ∀ r ≤ s,
      S05.parentTrace (d.1, y') h (φ r) = S05.parentTrace d g r :=
    fun r hr => (hp r hr).1
  refine ⟨φ, ht, hd, he, hg, hh, hend, hend', rfl, hc, hm, h0, htrace, ?_, ?_⟩
  · exact fun r hr => targets_prefix hd hg he hh hc hm h0 htrace hy hr
  · exact fun r hr => (hp r hr).2

theorem clock_eq_of_sameUntil {d : S05.MarkedD} {y' : ℂ}
    {g h : S05.Geometry} {s t : ℝ≥0}
    (hd : P112.Marks d) (he : P112.Marks (d.1, y'))
    (hg : P103.Tame g) (hh : P103.Tame h)
    (hend : EndpointRegular g) (hend' : EndpointRegular h)
    (hs : S44.SameUntil d.1.2 d.2 y' g h s t)
    (hy : S05.targetCollar (S05.targetComponent d g s) y') (γ : ℝ) :
    S05.quantumClock γ d g s = S05.quantumClock γ (d.1, y') h t := by
  obtain ⟨φ, ht, H⟩ := clockPrefix_of_sameUntil hd he hg hh hend hend' hs hy
  rw [← ht]
  exact H.quantumClock γ

end CriticalFK.P474
