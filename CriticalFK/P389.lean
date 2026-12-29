import CriticalFK.P389Bounds

noncomputable section
open Filter
open scoped Topology
namespace CriticalFK.P389
open S19

/-- Uniform terminal and full incidence decay, with no earlier statement assumed. -/
theorem U10_10_terminal_of : CriticalFK.S19.U10_10_terminal := by
  intro e ξ he c D hc hD
  obtain ⟨C, hC, hbudget⟩ := budget_linear
  obtain ⟨hr, hd, hb, hbδ, hgap⟩ := exponent_margins he
  refine terminal_at_parameters
    (f := fun P => ((1 + C) * D / c) * Real.log P *
      Real.exp (-(e.sigma - e.rho - e.delta) * Real.log P))
    (envelope_tendsto _ _ hgap) ?_
  intro P hP scale L hs hL hLD p k N hp hN
  have hlog := (Real.log_pos hP).le
  have hQ := proposed_lower hc hP hr hd.le hs hN
  obtain ⟨hi, ht⟩ := numerator_bounds hC hP hd.le hb hbδ (hbudget p hp.1) hp hN
  constructor
  · have h := ratio_bound (by positivity : 0 ≤ 1 + C) hD.le hc hlog
      hL hi hLD hQ
    simpa only [mul_comm (Real.exp ((e.b - 1) * N)) L] using h
  · intro hterm
    exact ratio_bound (by positivity) hD.le hc hlog hL (ht hterm) hLD hQ

#print axioms U10_10_terminal_of

end CriticalFK.P389
