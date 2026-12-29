import CriticalFK.S02StatementsCompatibility
import CriticalFK.S01StatementsLimit
import CriticalFK.S01StatementsLocalLaws

noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S02

/-- L2.10 existence step, p.20: exact P02.lemma_2_10 contract. The metric
version is a conclusion. from: U2_6_metric_input, D2.1, L2.2,
EssentialValueMeasurable, countable germ pasting. -/
def LocalVersionExists : Prop :=
  ∀ (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
    ∃ M : P02.MetricRule, P02.LocalMetricSystem ξ D M

/-- L2.10 similarity transfer, p.20: arbitrary local versions with the same
normalization inherit each fixed similarity. from: ReferenceSimilarity,
exact constant-homogeneous transfer. -/
def LocalSimilarityVersions : Prop :=
  ∀ (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
    ∀ M : P02.MetricRule, P02.LocalMetricSystem ξ D M → LocalSimilarity M

/-- L2.12 estimate step, pp.21–23, separated from existence of the Dirichlet
reference law for the logical assembly. from: E2_6, U2_12_UAC,
U2_12_Lusin, U2_12_SobolevBridge, U2_12_loop_test. -/
def OneAnnulusEstimate : Prop :=
  ∀ (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
    ∀ (U V : Window) (f : CoordinateChange U V) (K : Set ℂ),
    IsCompact K → K ⊆ (U : Set ℂ) →
    ∀ δ M q : ℝ, 0 < δ → 0 ≤ M → 0 < q → q < 1 →
      ∃ C : ℝ, 1 ≤ C ∧ ∃ r₀ : ℝ, 0 < r₀ ∧
        ∀ p ∈ K, ∀ r : ℝ, 0 < r → r < r₀ →
        ∀ u : ℂ → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) u (annulusA : Set ℂ) →
          SmoothBoundModConstants (annulusPlus : Set ℂ) M u →
          MeasurableSet (annulusTestEvent (localMetric ξ D)
            f.forward f.inverse p r δ C u) ∧
          ENNReal.ofReal (1 - q) ≤ gffLaw annulusA (fun _ => 0)
            (annulusTestEvent (localMetric ξ D) f.forward f.inverse p r δ C u)

/-- L2.13 countable-event step, p.23: prescribed countable patches and errors
share one event, while constants may vary with the patch and error. Includes
the lattice assertion as well as all-point displacement.
from: U2_13_failure, X-BorelCantelli, countable local AC transfer. -/
def CountableAnnulusSuccess : Prop :=
  ∀ (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (U V : Window) (f : CoordinateChange U V) (h : Ω → Fld U),
    P02.LocallyAC U P h → ∀ (K : ℕ → Set ℂ) (δ : ℕ → ℝ),
    (∀ n, IsCompact (K n) ∧ K n ⊆ (U : Set ℂ) ∧ 0 < δ n) →
    ∀ Λ : ℝ, 20 < Λ → ∃ C : ℕ → ℝ, (∀ n, 1 ≤ C n) ∧
      ∀ᵐ ω ∂P, ∀ n,
        AllPointSuccess (localMetric ξ D U (h ω))
          (pulledDistance (localMetric ξ D) f (h ω)) (K n) (δ n) (C n) ∧
        ∀ᶠ m in atTop, ∀ ij : ℤ × ℤ, gridCenter Λ m ij ∈ K n →
          ∃ j ∈ Finset.Icc m (2 * m),
            Successful (localMetric ξ D U (h ω))
              (pulledDistance (localMetric ξ D) f (h ω)) (δ n) (C n)
              (gridCenter Λ m ij) (scaleRadius Λ j)

/-- P2.14 all-versions step, p.24: exact general P02.proposition_2_14 contract.
This quantifies over arbitrary local versions, not just the selected one; the
assembly obtains the selected version's properties from L2_10.
from: L2_13, U2_14_Lipschitz, U2_14_sharp; alternative all-ξ library covariance. -/
def ConformalCovarianceOfLocalVersions : Prop :=
  ∀ (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
    ∀ M : P02.MetricRule, P02.LocalMetricSystem ξ D M → P02.FixedConformalCovariance M

/-- R2.17 selection step, pp.25–26: measurable essential orbit output on an
invariant good set. The final glue installs the explicit zero default.
from: P2.9, P2_14, P2_16, L2.8, EssentialValueMeasurable, X-Haar. -/
def OrbitEssentialSelection : Prop :=
  ∀ (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
    ∃ F : OrbitState → OrbitOutput, Measurable F ∧
      ∃ G : Set OrbitState, MeasurableSet G ∧ G ⊆ {x | OnMarkedOrbit x} ∧
        (∀ᵐ s ∂(ST2.Pcrit : Measure ST2.State), initialOrbitState s ∈ G ∧
          F (initialOrbitState s) = (ST2.criticalArea s.1, ST2.criticalMetric D s.1)) ∧
        ∀ f : ST2.Sphere ≃ₜ ST2.Sphere, ST2.IsMobius f →
          (∀ x, orbitAction f x ∈ G ↔ x ∈ G) ∧
          ∀ x ∈ G, F (orbitAction f x) = outputAction f (F x)

end CriticalFK.S02
