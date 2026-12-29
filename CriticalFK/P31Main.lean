import CriticalFK.P31CouplingAssembly

/-! # Symmetric Cauchy jumps and the critical stable limit

The construction uses one Poisson cloud for each independent coordinate and
transports its marks at every index. The resulting paths are measurable in
the actual vector Skorokhod J1 space. All stochastic assertions are conclusions.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P31

theorem cauchy_stable_coupling_exists (c : ℝ) (hc : 0 < c) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (N : Fin 2 → Ω → Measure JumpSpace)
      (Y : Bool → Index → Fin 2 → Ω → Path)
      (V : Bool → Index → Ω → GMCTilings.CadlagPath 2)
      (𝓕 : Fin 2 → Filtration ℝ≥0 ‹MeasurableSpace Ω›),
      Coupling P c N Y V 𝓕 := by
  obtain ⟨Ω, mΩ, P, N, Y, hP, hm, hN, hi, he, hR⟩ := independent_realizations c hc
  letI := mΩ
  letI := hP
  exact ⟨Ω, mΩ, P, N, Y, (fun skew r ω => vectorPath (fun i => Y skew r i ω)),
    (fun i => poissonFiltration (N i) P), coupling_of_realizations hc hm hN hi he hR⟩

end CriticalFK.P31
