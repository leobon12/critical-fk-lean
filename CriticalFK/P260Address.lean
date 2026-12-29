import CriticalFK.S09StatementsSpatial

/-! P260: finite-accuracy address extraction and the uniform flag mesh,
from the clauses of `PresentationInput` alone (pages 79 and 80). -/
noncomputable section
open Set Filter Topology
namespace CriticalFK.P260
open CriticalFK.S09

/-- The large cells are the finite set of addresses; a pair in a small cell is close. -/
theorem FiniteAccuracyAddress_of : CriticalFK.S09.FiniteAccuracyAddress := by
  intro x p hp ε hε
  obtain ⟨-, -, -, -, -, -, -, -, -, hfin, hpair, -, -⟩ := hp
  refine ⟨(hfin ε hε).toFinset, fun n u v huv => ?_⟩
  obtain ⟨a, ha, hu, hv⟩ := hpair n u v huv
  by_cases h : ε ≤ Metric.diam (p.data.limitCell a)
  · exact Or.inr ⟨a, by simpa using h, ha⟩
  · exact Or.inl ((Metric.dist_le_diam_of_mem
      (Metric.isBounded_of_compactSpace) hu hv).trans_lt (not_le.mp h))

/-- U5.16a: only finitely many parents matter at accuracy `ε`. -/
theorem U5_16a_of : CriticalFK.S09.U5_16a := by
  intro x p hp
  have hadd := FiniteAccuracyAddress_of x p hp
  obtain ⟨-, -, -, hsurj, -, hass, -, -, hloc, -, -, -, -⟩ := hp
  refine And.intro (fun n y => ?_) (fun ε hε => ?_)
  · obtain ⟨u, hu⟩ := hsurj n y
    rw [hass]
    exact ⟨p.quotient u, u, hu, rfl⟩
  · obtain ⟨J, hJ⟩ := hadd ε hε
    have hev : ∀ᶠ n in atTop, ∀ a ∈ J, ∀ zw ∈ p.localPairs n a, dist zw.1 zw.2 < ε :=
      (Filter.eventually_all_finset J).2 fun a _ => hloc a ε hε
    filter_upwards [hev] with n hn f y z hy hz a ha b hb
    rw [hass] at ha hb
    obtain ⟨u, rfl, rfl⟩ := ha
    obtain ⟨v, rfl, rfl⟩ := hb
    rcases hJ n u v ⟨f, hy, hz⟩ with h | ⟨c, hc, h⟩
    · exact h
    · have hd := hn c hc (p.quotient u, p.quotient v) h
      exact hd

end CriticalFK.P260
