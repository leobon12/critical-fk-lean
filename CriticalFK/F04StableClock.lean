import MoT.Pf.S02_B3b

/-! # A constructed half-stable clock for the Cauchy process.

The clock is obtained from a Poisson random measure. In particular its existence
does not enter the construction as an additional hypothesis.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace CriticalFK.F04.Subordination

theorem half_stable_clock_exists :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (T : ℝ≥0 → Ω → ℝ≥0),
      IsProbabilityMeasure P ∧ MoT.Pf.S02_B3b.Sub (1 / 2) P T := by
  obtain ⟨Ω, m, P, N, hP, _, hN⟩ := MoT.Pf.S02_B3.exists_subordinator (1 / 2)
  letI := m
  letI := hP
  obtain ⟨T, hT, _⟩ := MoT.Pf.S02_B3b.bridge (by norm_num : (1 / 2 : ℝ) ∈ Ioo 0 1) hN
  exact ⟨Ω, m, P, T, hP, hT⟩

#print axioms half_stable_clock_exists

end CriticalFK.F04.Subordination
