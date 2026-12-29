import CriticalFK.S09StatementsSwitches
import Mathlib.MeasureTheory.Constructions.Pi

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.S09

/-- The general real-increment weak Spitzer identity, without a lattice,
symmetry, integrability, or atomlessness assumption. The prefix is a finite
coordinate sum under the iid product measure. At n=0 it is exactly one.
The integer formulation `WeakSpitzer` is its specialization used by S08.
from: X_Spitzer, cycle decomposition with weak ties. -/
def WeakSpitzerReal : Prop :=
  ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ], ∀ z : ℝ, 0 ≤ z → z < 1 →
    (∑' n : ℕ, z ^ n *
      ((Measure.pi (fun _ : Fin n => μ)) {w | ∀ k ≤ n,
        0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), w i}).toReal) =
      Real.exp (∑' k : ℕ, z ^ (k + 1) / (k + 1) *
        ((Measure.pi (fun _ : Fin (k + 1) => μ))
          {w | 0 ≤ ∑ i : Fin (k + 1), w i}).toReal)

/-- Prefix-label measurability in the actual physical target category;
the real-valued specialization is `PrefixMeasurability`. Continuous maps
carry the Borel sigma algebra of their uniform topology.
from: measurable closed last-hit selection and continuous evaluation. -/
def PhysicalPrefixMeasurability : Prop :=
  ∀ (Ω Y : Type) [MeasurableSpace Ω]
    [MetricSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    (height : Ω → C(ContourTime, ℝ)) (physical : Ω → C(ContourTime, Y)),
    @Measurable _ _ _ (borel _) height →
    @Measurable _ _ _ (borel _) physical →
    ∀ (v : Ω → ContourTime) (h : Ω → ℝ), Measurable v → Measurable h →
      Measurable (fun ω => boundaryLabel ⟨height ω, physical ω⟩ (v ω) (h ω))

end CriticalFK.S09
