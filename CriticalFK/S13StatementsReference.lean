import CriticalFK.S13DefsBlocks
import CriticalFK.S13DefsGaussian
import CriticalFK.S03DefsUnits

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace CriticalFK.S13

/-- U7.4-data, pp.119–120. The four block variables have measurable codes,
with the entire countable payload retained. Parameter, entry and actual
projection are separate readouts. `Y` is the S12 tree/chart code.
from: D7.1, D7.3, D7.7, D7.10, L7.2; projection identification is L7.15. -/
def U7_4_data {B : ℕ} {X Y S U I G : Type}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace S]
    [MeasurableSpace U] [MeasurableSpace I] [MeasurableSpace G]
    [StandardBorelSpace U] [Nonempty U] [StandardBorelSpace G]
    (D : ChartExperiment B X Y S U I G) : Prop :=
  D.BorelData ∧ Measurable D.treeChart ∧ Measurable D.reconstruct

/-- D7.14, pp.120–121. The three explicitly normalized stages are probability
laws and their sequential experiment has exactly those conditional samplers.
The types A/O/D are the upstream raw words/runs, exact fiber, and true disks;
the recipe stores their masses, not hypotheses of independence or convergence.
from: L3.2, E3.3, L5.10, E5.1, D7.10, E7.1, L7.11, L7.12.
Repair: arbitrary invalid masses use the documented cemetery; finiteness and
nonzero mass on valid exact fibers are asserted separately below. -/
def D7_14 : Prop :=
  ∀ (A O D : Type) [MeasurableSpace A] [MeasurableSpace O] [MeasurableSpace D]
    [Countable A] [Countable O] [Countable D]
    [MeasurableSingletonClass A] [MeasurableSingletonClass O]
    [MeasurableSingletonClass D] (r : ReferenceRecipe A O D) (P : ℝ),
    IsProbabilityMeasure (firstLaw r P) ∧
    (∀ a, IsProbabilityMeasure (completionLaw r P a)) ∧
    (∀ o, IsProbabilityMeasure (terminalLaw r o)) ∧
    Measurable (completionLaw r P) ∧ Measurable (terminalLaw r) ∧
    IsProbabilityMeasure (referenceExperiment r P) ∧
    referenceExperiment r P =
      (firstLaw r P ⊗ₘ kernelOrZero (completionLaw r P)) ⊗ₘ
        kernelOrZero (fun z : A × O => terminalLaw r z.2)

/-- D7.14-raw, p.120. Exact iid word and untilted designated-run normalizers.
Negative-step decorations and positive ordinary-step tilts belong to the supplied
true E5.1 step mass; a designated chunk has no terminal filling factor here.
from: E5.1; elementary geometric series and finite products. -/
def D7_14_raw : Prop :=
  (∀ n : ℕ, ∑' runs : List ℕ, chunkMass n runs = 1) ∧
  ∀ (Step : Type) [Countable Step] (p : Step → ℝ≥0∞),
    (∑' a, p a) = 1 → ∀ n, ∑' w : List Step, rawWordMass p n w = 1

/-- D7.14-fiber, p.121. Exact nonempty affine fibers carry a finite strictly
positive Gaussian normalizer. Fiber discreteness is the integer lattice;
no saturation or real-span replacement is permitted.
from: L7.11; Gaussian summability. -/
def D7_14_fiber : Prop :=
  ∀ (d : ℕ) (F : Set (Fin d → ℤ)), F.Nonempty →
  ∀ P σ : ℝ, 0 < P → 0 < σ → ∀ mean : Fin d → ℝ,
    0 < (atomicLaw (fiberMass F P σ mean)) univ ∧
    (atomicLaw (fiberMass F P σ mean)) univ < ∞ ∧
    IsProbabilityMeasure (fiberLaw F P σ mean) ∧
    fiberLaw F P σ mean F = 1

/-- U7.4-gaussian, p.121. Fixed-rank affine lattice Gaussian sums converge
uniformly over compact offset/mean/variance families, with variance bounded
away from zero. Coordinate volume equals plane volume/covolume, so the
normalizer includes the exact lattice covolume. Rank zero is included.
from: L7.11; finite-dimensional Riemann sums and uniform Gaussian tails.
Repair: bounded path windows are not called compact; only this Euclidean
parameter set is compact. Offsets are scaled offsets, hence o(P) raw changes
are included by the sequential clause. -/
def U7_4_gaussian : Prop :=
  ∀ r d : ℕ, ∀ L : (Fin r → ℝ) →ₗ[ℝ] (Fin d → ℝ), Function.Injective L →
  (∀ K : Set ((Fin d → ℝ) × (Fin d → ℝ) × ℝ), IsCompact K →
    (∀ θ ∈ K, 0 < θ.2.2) →
    (∀ ε : ℝ, 0 < ε → ∃ P₀ : ℝ, ∀ P : ℝ, P₀ < P →
      ∀ θ ∈ K, |affineGaussianSum L P θ.1 θ.2.1 θ.2.2 -
        gaussianNormalizer L θ.1 θ.2.1 θ.2.2| < ε) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ θ ∈ K,
      c ≤ gaussianNormalizer L θ.1 θ.2.1 θ.2.2)) ∧
  (∀ (P : ℕ → ℝ) (a m : ℕ → Fin d → ℝ) (σ : ℕ → ℝ)
      (a₀ m₀ : Fin d → ℝ) (σ₀ : ℝ),
    Tendsto P atTop atTop → (∀ j, 0 < P j) → (∀ j, 0 < σ j) → 0 < σ₀ →
    Tendsto a atTop (𝓝 a₀) → Tendsto m atTop (𝓝 m₀) → Tendsto σ atTop (𝓝 σ₀) →
    S03.WeakLimit (fun j => scaledAffineGaussian L (P j) (a j) (m j) (σ j))
      (affineGaussianLimit L a₀ m₀ σ₀))

/-- U7.4-gaussian-ratio, p.121. Two positive Gaussian choices give the ratio
of normalized limiting densities on every convergent supported point sequence.
from: U7.4-gaussian. The two samplers use the same rank, fiber and scale. -/
def U7_4_gaussian_ratio : Prop :=
  ∀ r d : ℕ, ∀ L : (Fin r → ℝ) →ₗ[ℝ] (Fin d → ℝ), Function.Injective L →
  ∀ (P : ℕ → ℝ) (a : ℕ → Fin d → ℝ) (a₀ m₁ m₂ : Fin d → ℝ)
    (σ₁ σ₂ : ℝ) (x : ℕ → Fin d → ℝ) (x₀ : Fin d → ℝ),
  Tendsto P atTop atTop → (∀ j, 0 < P j) →
  Tendsto a atTop (𝓝 a₀) → Tendsto x atTop (𝓝 x₀) → 0 < σ₁ → 0 < σ₂ →
  Tendsto (fun j =>
    (gaussian m₁ σ₁ (x j) / affineGaussianSum L (P j) (a j) m₁ σ₁) /
    (gaussian m₂ σ₂ (x j) / affineGaussianSum L (P j) (a j) m₂ σ₂)) atTop
    (𝓝 ((gaussian m₁ σ₁ x₀ / gaussianNormalizer L a₀ m₁ σ₁) /
      (gaussian m₂ σ₂ x₀ / gaussianNormalizer L a₀ m₂ σ₂)))

end CriticalFK.S13
