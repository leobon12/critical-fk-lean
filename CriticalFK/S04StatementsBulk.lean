import CriticalFK.S04Statements6

/-! Concrete S01 integration, added as soon as its owner published the
canonical area objects. The general limit passages remain available, but
applications need not supply an unproved convergence hypothesis. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal Classical
namespace CriticalFK.S04

/-- U4.2-local-chaos, interior continuous-correction packet, pp.34–35.
Both fields use S01's canonical critical derivative chaos.
from: E2.1, L2.2, U4.2-local-chaos; multiplication of measures. -/
def U4_2_local_bulk_correction : Prop :=
  ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω), IsProbabilityMeasure P →
    ∀ (U : Window) (H : Ω → Fld U) (u : ℝ → Ω → ℂ → ℝ) (v : Ω → ℂ → ℝ),
      Measurable H → LocGFF U (P.map H) →
      Measurable (fun p : ℝ × Ω × ℂ => u p.1 p.2.1 p.2.2) →
      Measurable (fun p : Ω × ℂ => v p.1 p.2) →
      (∀ᵐ ω ∂P, ContinuousOn (v ω) (points U) ∧
        ∀ γ ∈ Ioo (0:ℝ) 2, ContinuousOn (u γ ω) (points U)) →
      (∀ K : Set ℂ, IsCompact K → K ⊆ points U →
        InProbability P (𝓝[<] (2:ℝ))
          (fun γ ω => compactSup K (fun z => u γ ω z - v ω z)) (fun _ => 0)) →
      LocalMeasureProbability P (points U) (𝓝[<] (2:ℝ))
        (fun γ ω => CriticalFK.S01.normalizedChaos γ (H ω + regular U (u γ ω)))
        (fun ω => (CriticalFK.S01.criticalChaos (H ω)).withDensity
          (fun z => ENNReal.ofReal (Real.exp (2*v ω z))))


end CriticalFK.S04
