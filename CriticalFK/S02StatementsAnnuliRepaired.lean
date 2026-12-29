import CriticalFK.S02DefsAnnuliMeasurable
import CriticalFK.S02StatementsAnnuli

noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S02

/-- U2.12-loop-test Borel-class obligation, pp.22–23. Local geodesicity follows
from the locally compact length metric property; this must be a Borel class of
codes before a relative Borel loop test can be extended to all inputs.
from: countable compact exhaustion and finite-chain characterization of length. -/
def ValidInternalMetricsBorel : Prop :=
  MeasurableSet {d : P02.Distance annulusB | ValidInternalMetric d}

/-- U2.12-loop-test measurable extension, pp.22–23: invalid metric codes are
rejected, explicitly. from: ValidInternalMetricsBorel, U2_12_loop_test,
compact suprema/infima and continuity of endpoint evaluations. -/
def U2_12_guarded_tests : Prop :=
  ∀ M : P02.MetricRule, (∀ U, Measurable (M U)) →
    ∀ (f g : ℂ → ℂ) (p : ℂ) (r δ C : ℝ) (u : ℂ → ℝ),
    Measurable (fun h : Fld annulusA => oldAnnulusInput h u) →
    Measurable (fun h : Fld annulusA => newAnnulusInput h u f g p r) →
    ContinuousOn (normalizedMap f p r) (annulusB : Set ℂ) →
    MeasurableSet (measurableAnnulusTestEvent M f g p r δ C u)

/-- L2.12 estimate, pp.21–23, REPAIRED by rejecting invalid metric inputs.
Constants, coupling, domain buffers, smooth bound and probability are unchanged.
from: E2_6, U2_12_UAC, U2_12_Lusin, U2_12_SobolevBridge,
U2_12_loop_test, U2_12_guarded_tests. -/
def OneAnnulusEstimate_repaired : Prop :=
  ∀ (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
    ∀ (U V : Window) (f : CoordinateChange U V) (K : Set ℂ),
    IsCompact K → K ⊆ (U : Set ℂ) →
    ∀ δ M q : ℝ, 0 < δ → 0 ≤ M → 0 < q → q < 1 →
      ∃ C : ℝ, 1 ≤ C ∧ ∃ r₀ : ℝ, 0 < r₀ ∧
        ∀ p ∈ K, ∀ r : ℝ, 0 < r → r < r₀ →
        ∀ u : ℂ → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) u (annulusA : Set ℂ) →
          SmoothBoundModConstants (annulusPlus : Set ℂ) M u →
          MeasurableSet (measurableAnnulusTestEvent (localMetric ξ D)
            f.forward f.inverse p r δ C u) ∧
          ENNReal.ofReal (1 - q) ≤ gffLaw annulusA (fun _ => 0)
            (measurableAnnulusTestEvent (localMetric ξ D) f.forward f.inverse p r δ C u)

/-- L2.12, pp.21–23, REPAIRED measurable event. This replaces L2_12.
from: Dirichlet GFF existence, OneAnnulusEstimate_repaired. -/
def L2_12_repaired : Prop :=
  IsProbabilityMeasure (gffLaw annulusA (fun _ => 0)) ∧
  GFF (gffLaw annulusA (fun _ => 0)) id (fun _ => 0) ∧ OneAnnulusEstimate_repaired

/-- U2.13 conditioning measurability, p.23: Borel JOINTLY in the Dirichlet
sample and continuous harmonic addition, which is needed before conditioning.
This is stronger than separate measurability for each fixed addition.
from: joint distributional pullback, ValidInternalMetricsBorel,
U2_12_loop_test and compact endpoint tests. -/
def U2_13_joint_tests : Prop :=
  ∀ M : P02.MetricRule, (∀ U, Measurable (M U)) →
    ∀ (f g : ℂ → ℂ) (p : ℂ) (r δ C : ℝ),
      ContinuousOn (normalizedMap f p r) (annulusB : Set ℂ) →
      DifferentiableOn ℂ (normalizedInverse f g p r) (annulusB : Set ℂ) →
      (∀ z ∈ (annulusB : Set ℂ), deriv (normalizedInverse f g p r) z ≠ 0) →
      MapsTo (normalizedInverse f g p r) (annulusB : Set ℂ) (annulusA : Set ℂ) →
      MeasurableSet {hu : Fld annulusA × C(annulusA, ℝ) |
        hu.1 ∈ measurableAnnulusTestEvent M f g p r δ C (annularAddition hu.2)}

end CriticalFK.S02
