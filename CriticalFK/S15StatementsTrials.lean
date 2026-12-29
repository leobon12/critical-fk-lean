import CriticalFK.S15StatementsLocal
import CriticalFK.S15StatementsGaussian
import Mathlib.Probability.Kernel.CondDistrib

noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.S15

/-- U8.2-harmonic, pp.141–142. The predictable-sampling bound needed BEFORE
conditioning on the whole circle path. Distinct stopping-time leaders, with at
most C₀N indices, have controlled forward increments simultaneously in every
fixed offset, with an allocated summable tail. Profiles must then be regressed,
not incorrectly treated as independent of their selecting path.
from: U8.2-clumps, U8.2-regression; X-Gaussian, X-BM. -/
def U8_2_harmonic : Prop :=
  ∀ (T : ℝ≥0) (C₀ B : ℝ), 0 < T → 0 < C₀ → 0 < B →
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (n : ℕ) (τ : Fin n → (ℕ → ℝ) → ℕ),
      1 ≤ N → (n : ℝ) ≤ C₀ * N →
      (∀ ω, StrictMono (fun i => τ i ω)) →
      (∀ i j, @MeasurableSet (ℕ → ℝ)
        (restrictionSigma (fun (ω : ℕ → ℝ) (k : Fin (j+1)) => ω k)) {ω | τ i ω ≤ j}) →
      walkLaw T {ω | ∃ s : ℕ,
        C * (s + 1 : ℕ) ^ 2 * N < ∑ i, (ω (τ i ω + s + 1)) ^ 2} ≤
          ENNReal.ofReal (Real.exp (-B * N))

/-- Conditional Gaussian profiles: an operator bound on EVERY deterministic
sublist, together with a squared regression-mean bound, controls all but ηN
selected profiles. This is a general finite-dimensional Gaussian assertion;
means are retained explicitly, including under the terminal tilt.
The hypothesis is on the TRACE (p. 141), not on the dimension d: H does not depend on d, so finite-dimensional
truncations of profiles in L² are allowed.
from: U8.2-harmonic, U8.2-regression; X-Gaussian. -/
def U8_2_harmonic_profiles : Prop :=
  ∀ (C B η : ℝ), 0 < C → 0 < B → 0 < η →
    ∃ H : ℝ, 0 < H ∧ ∀ (n d N : ℕ) (P : Measure (Fin n → Fin d → ℝ)),
      IsProbabilityMeasure P → 1 ≤ N →
      (∑ i, ∑ a, variance (fun z => z i a) P) ≤ C * N →
      IsGaussianProcess (fun ij : Fin n × Fin d => fun z => z ij.1 ij.2) P →
      (∑ i, ∑ a, (∫ z, z i a ∂P)^2) ≤ C * N →
      (∀ v : Fin n → Fin d → ℝ,
        (∑ i, ∑ a, ∑ j, ∑ b, v i a * v j b *
          covariance (fun z => z i a) (fun z => z j b) P) ≤
            C * ∑ i, ∑ a, (v i a)^2) →
      P {z | η * N < ((Finset.univ.filter
        (fun i => H^2 < ∑ a, (z i a)^2)).card : ℝ)} ≤
          ENNReal.ofReal (Real.exp (-B * N))

/-- U8.2-delay, p.142. First passage from a W-lower level takes more than L
samples with reflection probability O((W+sqrt(log L))/sqrt L). The count form
uses separated label classes and a conditional bound, not marginal independence.
from: U8.2-clumps, U8.2-harmonic; X-BM. -/
def U8_2_delay : Prop :=
  (∀ T : ℝ≥0, 0 < T → ∃ C : ℝ, 0 < C ∧
    ∀ (W : ℝ) (L : ℕ), 0 < W → 1 ≤ L →
      walkLaw T {ω | ∀ j ≤ L, walk 0 ω j < W} ≤
        ENNReal.ofReal (C * (W + 1 + Real.sqrt (Real.log (L+1))) / Real.sqrt L)) ∧
  (∀ (T : ℝ≥0) (α W B η : ℝ), 0 < T → 0 < α → 0 < W → 0 < B → 0 < η →
    ∃ L : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ (N : ℕ) (G : Finset ℤ) (d x : ℝ), 1 ≤ N → GoodLabels α N G →
        (∀ i ∈ G, x < labelHeight d i - W) →
        walkLaw T {ω | η * N < ((G.filter (fun i =>
          ¬ DelayedHit (walk x ω) 0 L (labelHeight d i) W)).card : ℝ)} ≤
            ENNReal.ofReal (C * Real.exp (-B * N)))

/-- U8.2-trials, p.142. Exterior-measurable selection preserves the actual
product law of local innovations and private pools. General kernel form, with
selection in the conditioning input, followed by the full stopped-grid assembly.
The second clause is the all-point conclusion after applying the other shell
packets to this same joint construction; it is not an input hypothesis.
from: U8.2-candidates, U8.2-stops, U8.2-clumps, U8.2-harmonic,
U8.2-delay, U8.2-overlap, T7.17, C7.25, L7.20, L7.22. -/
def U8_2_trials : Prop :=
  (∀ (E V : Type) [MeasurableSpace E] [MeasurableSpace V] [StandardBorelSpace V]
    (P : Measure E) [IsProbabilityMeasure P] (n : ℕ)
    (κ : Fin n → Kernel E V) [∀ i, IsMarkovKernel (κ i)]
    (selected : E → Finset (Fin n)) (bad : Fin n → E → Set V) (q : ℝ≥0∞),
    Measurable selected → (∀ i, MeasurableSet {p : E × V | p.2 ∈ bad i p.1}) →
    (∀ e i, i ∈ selected e → κ i e (bad i e) ≤ q) →
    ∀ r : ℝ, 1 ≤ r →
      ∀ e, (∫⁻ v, ENNReal.ofReal r ^
        ((selected e).filter (fun i => v i ∈ bad i e)).card
        ∂Measure.pi (fun i => κ i e)) ≤
          (1 + (ENNReal.ofReal r - 1) * q) ^ (selected e).card) ∧
  AlignedShellConclusion

/-- U8.2-overlap, p.142. At intersecting same-label enlarged disks, a bound on
level separation yields a uniform multiplicity. Perturbation stability is stated
as equality of the actual circle/delay data, not an arbitrary local Weyl change.
from: U8.2-delay, U8.2-harmonic. -/
def U8_2_overlap : Prop :=
  ∀ (g : ShellGeometry) (L : ℕ), g.Valid →
    ∃ M : ℕ, ∀ S : Finset GridCode,
      (∀ c ∈ S, ∀ d ∈ S, (gridShell g c).label = (gridShell g d).label →
        (enlargedDisk g (gridShell g c) ∩ enlargedDisk g (gridShell g d)).Nonempty →
        Int.natAbs ((gridShell g c).level - ((gridShell g d).level : ℤ)) ≤ L) →
      OverlapAtMost g M (S.image (gridShell g))

/-- Fixed-N transfer: finite tests have one common eventual index. It is never
claimed uniformly in N, in all ring radii, or in an infinite shell collection.
from: L7.20; finite intersections of eventual statements. -/
def U8_2_trials_finite_transfer : Prop :=
  ∀ (ι : Type) (S : Finset ι) (P : ℕ → ι → Prop),
    (∀ i ∈ S, ∀ᶠ n in atTop, P n i) → ∀ᶠ n in atTop, ∀ i ∈ S, P n i
end CriticalFK.S15
