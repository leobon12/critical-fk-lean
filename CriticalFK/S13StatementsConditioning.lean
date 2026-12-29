import CriticalFK.S13DefsReference

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace CriticalFK.S13
open CriticalFK.F08

/-- L7.13, p.120. Independent pairs, completion, finite-positive known tilt,
and nuisance sampling give separate reference posteriors after projection.
Repair: a joint-measure identity, with one measurable version in the entry
parameter; no pointwise conditional probability on null trees.
from: X-StdBorel; CriticalFK.F08.conditioning_independent_blocks. -/
def L7_13 : Prop :=
  ∀ {ι C Z : Type} [Fintype ι]
    [MeasurableSpace C] [MeasurableSpace Z] {S U I G : ι → Type}
    [∀ i, MeasurableSpace (S i)] [∀ i, MeasurableSpace (U i)]
    [∀ i, MeasurableSpace (I i)] [∀ i, MeasurableSpace (G i)]
    [∀ i, StandardBorelSpace (U i)] [∀ i, Nonempty (U i)]
    [∀ i, StandardBorelSpace (G i)]
    (μ : ∀ i, Measure (S i × U i)) [∀ i, IsProbabilityMeasure (μ i)]
    (q : Kernel (∀ i, S i) C) [IsMarkovKernel q]
    (e : ∀ i, ((∀ i, S i) × C) → I i) (he : ∀ i, Measurable (e i))
    (g : ∀ i, U i × I i → G i) (hg : ∀ i, Measurable (g i))
    (w : ((∀ i, S i) × C) → ℝ≥0∞) (hw : Measurable w)
    (hw0 : (∫⁻ x, w x ∂((Measure.pi (fun i => (μ i).fst)) ⊗ₘ q)) ≠ 0)
    (hwfin : (∫⁻ x, w x ∂((Measure.pi (fun i => (μ i).fst)) ⊗ₘ q)) ≠ ∞)
    (r : Kernel ((∀ i, S i) × C) Z) [IsMarkovKernel r],
    let R := (Measure.pi μ).map (fun z => ((fun i => (z i).1), fun i => (z i).2))
    let P := extend (tilt (extend R q) (fun z => w z.1)) r
    let J := reveal P (readings g (fun i z => e i z.1))
    J = J.fst ⊗ₘ posteriorKernel μ g hg
      (fun i z => z.1.1 i) (fun i => (measurable_pi_apply i).comp measurable_fst.fst)
      (fun i z => e i z.1) (fun i => (he i).comp measurable_fst)

end CriticalFK.S13
