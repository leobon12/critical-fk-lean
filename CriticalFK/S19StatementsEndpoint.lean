import CriticalFK.S19StatementsRecurrence
import CriticalFK.S19DefsCircuitRepair

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology Classical
namespace CriticalFK.S19

/-- U10.10-circuits, p.179. All-point primal circuits with fixed spatial
buffers and short detours around the ENTIRE finite exceptional set, on the
same extraction. A fixed-point a.e. statement would be too weak.
from: C2_15, P2_16, P8_1, P9_9, P8_5; X-DG-topology, X-Jordan. -/
def U10_10_circuits {Ω : Type} [MeasurableSpace Ω]
    (J : JointExtraction Ω) (μ : Measure Ω) (b : ℕ → ℝ) : Prop :=
  SmallPrimalCircuits J μ b ∧ ∀ᵐ ω ∂ μ, ShortDetours (J.metric ω) (J.excluded ω)

/-- U10.10-contradiction, pp.179–180. Uniform endpoint modulus under the
original marked rooted sphere law. The contradiction keeps its binary failure
indicator in the joint extraction, and uses nonconstancy only on the available
side of a positive lifetime. Dependencies are not assumed in the proposition.
from: U10_10_approximation, U10_10_nonconstant, U10_10_circuits, L10_7. -/
def U10_10_contradiction (b : ℕ → ℝ) : Prop := EndpointContinuity b

/-- U10.10-diameter, p.180. GENERAL finite-spatial-chain lemma on any
connected compact metric space. Explicit dense vertices and the spatial
modulus are essential; compactness alone is insufficient.
from: U10_10_contradiction, P8_5 (for the sphere specialization). -/
def U10_10_diameter : Prop :=
  ∀ {X Ω : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] [ConnectedSpace X] [Nonempty X]
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Vtx : ℕ → Type) [∀ n, Fintype (Vtx n)]
    (x : (n : ℕ) → Ω → Vtx n → X)
    (d : (n : ℕ) → Ω → Vtx n → Vtx n → ℝ),
    (∀ n u, Measurable (fun ω => x n ω u)) →
    (∀ n u v, Measurable (fun ω => d n ω u v)) →
    (∀ᵐ ω ∂ μ, ∀ n u v w, d n ω u w ≤ d n ω u v + d n ω v w) →
    (∀ r > 0, Tendsto (fun n => μ {ω | ∃ z : X, ∀ v, r ≤ dist z (x n ω v)})
      atTop (𝓝 0)) →
    (∀ ε > 0, ∀ η > 0, ∃ r > 0, ∀ᶠ n in atTop,
      μ {ω | ∃ u v, dist (x n ω u) (x n ω v) ≤ r ∧ ε < d n ω u v} ≤ ENNReal.ofReal η) →
    ∀ η > 0, ∃ M > 0, ∀ᶠ n in atTop,
      μ {ω | ∃ u v, M < d n ω u v} ≤ ENNReal.ofReal η

/-- Sphere specialization; from: U10_10_diameter, U10_10_contradiction,
P8_5. Separate target so the final assembly uses logic alone. -/
def U10_10_diameter_sphere (b : ℕ → ℝ) : Prop := DiameterTight b

/-- U10.10-identification, p.180. Uniform ALL-PAIR error, vertex density,
and both Hausdorff inclusions, on the SAME common rigid joint extraction.
The scalar is J.factor, a deterministic real, not a new random scalar or one
asserted to agree across all initially chosen subsequences. Field/area/loop
coordinates on this coupling are retained, so the assertion is joint with them.
from: U10_10_contradiction, U10_10_diameter, U10_10_circuits, P9_9, P2_16, P8_5. -/
def U10_10_identification {Ω : Type} [MeasurableSpace Ω]
    (J : JointExtraction Ω) (μ : Measure Ω) (b : ℕ → ℝ) : Prop :=
  J.Identified μ b ∧ J.Companions μ ∧ ∀ ε > 0,
    Tendsto (fun n => μ {ω | ¬ GraphClose (J.sample n ω) (J.metric ω)
      J.factor (b (J.index n)) ε}) atTop (𝓝 0)

/-- P10.10, pp.177–180. Full endpoint contract for the designated P9.9
scale b(n)=S18.scale a (S03.B(n+1)) and a common rigid joint extraction J.
It includes marked endpoints and every further compact-graph limit. Parameter
records contain no assumed S19 conclusions; the model specialization must
supply its actual quantile sequence and joint readers, not arbitrary data.
from: P10_9, P10_6, L10_7, P9_9, C2_15, P2_16, P8_5,
U10_10_approximation, U10_10_nonconstant, U10_10_circuits,
U10_10_contradiction, U10_10_diameter_sphere, U10_10_identification. -/
def P10_10 {Ω : Type} [MeasurableSpace Ω]
    (a : ℕ → ℝ) (J : JointExtraction Ω) (μ : Measure Ω) : Prop :=
  let b := fun n => S18.scale a (S03.B (n + 1))
  EndpointContinuity b ∧ DiameterTight b ∧ J.Identified μ b ∧ J.Companions μ ∧
    ∀ ε > 0, Tendsto (fun n => μ {ω | ¬ GraphClose (J.sample n ω) (J.metric ω)
      J.factor (b (J.index n)) ε}) atTop (𝓝 0)

end CriticalFK.S19
