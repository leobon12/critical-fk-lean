import CriticalFK.P31RealizationAssembly
import CriticalFK.P31StableScaling

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P31

theorem transported_realization {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure JumpSpace} {c : ℝ} (hc : 0 < c) (r : Index) (skew : Bool)
    (hN : MoT.Lev.IsPoisson N (intensity c 1 false) P) (hm : Measurable N) :
    ∃ Y : Ω → Path,
      (∀ᵐ ω ∂P, eval (Y ω) = signedLimit c r skew (transportAtoms r skew (N ω))) ∧
      Realization P c r skew Y (fun ω => transportAtoms r skew (N ω)) (poissonFiltration N P) := by
  have hNp := transport_poisson hc.le r skew hN
  have hmp := (measurable_transportAtoms r skew).comp hm
  obtain ⟨Y, hmY, he, _⟩ := path_construction hNp hmp hc.le
  exact ⟨Y, he, realization_of_stable hc r skew hN hm hmY he
    (path_stable hc r skew hNp hmp hmY he)⟩

end CriticalFK.P31
