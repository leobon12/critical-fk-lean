import CriticalFK.S13StatementsReference
import CriticalFK.S13StatementsProjection
import CriticalFK.S13StatementsEmbedding

noncomputable section
open MeasureTheory ProbabilityTheory
namespace CriticalFK.S13

/-- L7.15-reconstruction, pp.122–123. Reconstruct every coordinate of the
upstream measured tree/chart from actual local and nuisance continuations.
from: L7.15-stabilization-by-test, L7.15-volume, finite exhaustive branch cases.
This is an almost-sure code equality, including caller IDs and side orientations. -/
def L7_15_reconstruction {B : ℕ} {X Y S U I G : Type}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace S]
    [MeasurableSpace U] [MeasurableSpace I] [MeasurableSpace G]
    [StandardBorelSpace U] [Nonempty U] [StandardBorelSpace G]
    (D : ChartExperiment B X Y S U I G) : Prop :=
  ∀ᵐ z ∂D.actual, D.treeChart z = D.reconstruct (D.observable z)

/-- L7.18-neutral-profile, p.126. Neutrality for the SAME fixed spatial profile
vector, after its identification by all-lift envelopes in the new embedding.
from: L7.18-marks, U7.4-embedded, U7.4-embedded-compatible,
L7.4, U7.4-envelope. This is not neutrality of a chart-dependent chosen readout. -/
def L7_18_neutral_profile {X Ξ V : Type} [MeasurableSpace X]
    [MeasurableSpace Ξ] [MeasurableSpace V]
    (P : Measure ((X × Ξ) × V)) (K : Kernel X V) : Prop :=
  P = P.fst ⊗ₘ K.comap Prod.fst measurable_fst

end CriticalFK.S13
