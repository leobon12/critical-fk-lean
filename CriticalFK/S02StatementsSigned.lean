import CriticalFK.S02DefsTorus
import CriticalFK.P05TorusArea
import Mathlib.MeasureTheory.Measure.Haar.Unique

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open LQGMetric.SupTail
open scoped ENNReal NNReal Classical
namespace CriticalFK.S02

/-- U2.18-maximum analytic step, p.26: exact P05 contract, general centered
Gaussian processes satisfying the displayed covariance bounds.
from: X-GaussianTail and dyadic chaining; P05.maximum_of_covariance_bounds. -/
def MaximumFromCovariance : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (H : ℝ → ℂ → Ω → ℝ) (A C : ℝ), 0 < A → 0 ≤ C →
    (∀ r ∈ Ioo (0 : ℝ) 1, IsGaussianProcess (H r) P) →
    (∀ r ∈ Ioo (0 : ℝ) 1, ∀ z, ∫ ω, H r z ω ∂P = 0) →
    (∀ r ∈ Ioo (0 : ℝ) 1, ∀ ω,
      ContinuousOn (fun z => H r z ω) (ferniqueBox 0 1)) →
    (∀ r ∈ Ioo (0 : ℝ) 1, ∀ z ∈ ferniqueBox 0 1,
      Var[H r z; P] ≤ Real.log r⁻¹ + C) →
    (∀ r ∈ Ioo (0 : ℝ) 1, ∀ z ∈ ferniqueBox 0 1,
      ∀ w ∈ ferniqueBox 0 1, ‖z - w‖ ≤ r →
        ∫ ω, (H r w ω - H r z ω) ^ 2 ∂P ≤ A * ‖z - w‖ / r) →
    ∃ K : ℝ, 0 < K ∧
      Tendsto (fun r => P {ω | ∃ z ∈ ferniqueBox 0 1,
        2 * Real.log r⁻¹ + K * Real.log (Real.log r⁻¹) < H r z ω})
        (𝓝[>] 0) (𝓝 0)

/-- U2.18-maximum torus bridge, p.26: existence and exact spectral covariance,
plus the analytic bounds for the ACTUAL torus circle field. The generic P05
maximum theorem alone does not discharge this obligation.
from: torus Green function, Gaussian realization, circle averaging. -/
def TorusCircleInput : Prop :=
  TorusCircleSpecification torusCircleLaw ∧
  ∃ A C : ℝ, 0 < A ∧ 0 ≤ C ∧
    ∀ r ∈ Ioo (0 : ℝ) 1, ∀ z ∈ ferniqueBox 0 1,
      Var[fun X : TorusCircleSample => X r z; torusCircleLaw] ≤ Real.log r⁻¹ + C ∧
      ∀ w ∈ ferniqueBox 0 1, ‖z - w‖ ≤ r →
        ∫ X, (X r w - X r z) ^ 2 ∂torusCircleLaw ≤ A * ‖z - w‖ / r

/-- U2.18-maximum, p.26: probability tending to one, NOT an almost-sure ceiling
simultaneously at all radii. The supremum ranges over the entire torus.
from: TorusCircleInput, MaximumFromCovariance. -/
def U2_18_maximum : Prop :=
  TorusCircleSpecification torusCircleLaw ∧
    ∃ K : ℝ, 0 < K ∧
      Tendsto (fun r => torusCircleLaw {X | ∃ z ∈ ferniqueBox 0 1,
        2 * Real.log r⁻¹ + K * Real.log (Real.log r⁻¹) < X r z})
        (𝓝[>] 0) (𝓝 0)

/-- U2.18-smallsets quantitative step, p.26: whole-torus normalization, exact
Markov bound. Finite measures need not have integrable total mass.
from: X-Haar, bounded normalization, Markov inequality. -/
def SmallSetBound : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (V : Ω → Measure P05.Torus), Measurable V →
    (∀ᵐ ω ∂P, V ω univ < ⊤) →
    (∀ t : P05.Torus, P.map (fun ω => (V ω).map (fun x => t + x)) = P.map V) →
    (∃ c : ℝ≥0∞, c ≤ 1 ∧ ∀ B : Set P05.Torus, MeasurableSet B →
      (∫⁻ ω, normalizedVariation (V ω) B ∂P) = c * P05.torusArea B) ∧
    ∀ a R : ℝ, 0 < a → 0 ≤ R → ∀ B : Set P05.Torus, MeasurableSet B →
      P {ω | ENNReal.ofReal a < V ω B} ≤
        P {ω | ENNReal.ofReal R < V ω univ} +
          ENNReal.ofReal ((1 + R) / a) * P05.torusArea B

/-- U2.18-smallsets, p.26: exact general P05 contract on an arbitrary compact
abelian group with normalized Haar measure and any index filter. In particular,
sets are deterministic and the total-mass cutoff is chosen before their area.
from: SmallSetBound (general Haar version), X-Haar;
P05.stationary_small_sets. -/
def U2_18_smallsets : Prop :=
  ∀ {G Ω I : Type} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [CompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace Ω]
    (mH : Measure G) [Measure.IsAddHaarMeasure mH] [IsProbabilityMeasure mH]
    (P : Measure Ω) [IsProbabilityMeasure P] (V : I → Ω → Measure G),
    (∀ i, Measurable (V i)) →
    (∀ i (t : G), P.map (fun ω => (V i ω).map (fun x => t + x)) = P.map (V i)) →
    ∀ l : Filter I,
    (∀ η : ℝ≥0, 0 < η → ∃ R : ℝ≥0,
      ∀ᶠ i in l, P {ω | (R : ℝ≥0∞) < V i ω univ} ≤ η) →
    ∀ a η : ℝ≥0, 0 < a → 0 < η → ∃ δ : ℝ≥0, 0 < δ ∧
      ∀ᶠ i in l, ∀ B : Set G, MeasurableSet B → mH B ≤ δ →
        P {ω | (a : ℝ≥0∞) < V i ω B} ≤ η

/-- L2.18 definition-validity obligations, pp.26–27: signed measures really
have the displayed densities on compact patches. No integrability is hidden in
their total definition. from: E2.1, L2.2, circle-average continuity. -/
def L2_18_integrability : Prop :=
  ∀ (U : Window) (P : Measure (Fld U)) [IsProbabilityMeasure P], S01.LocalAC U P →
    ∀ K : Set ℂ, IsCompact K → K ⊆ (U : Set ℂ) →
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ h ∂P,
        Integrable (signedDensity h ε) (volume.restrict K)) ∧
      (∀ ε > 0, AEMeasurable (fun h => negativeApprox h ε K) P ∧
        AEMeasurable (fun h => variationApprox h ε K) P) ∧
      (∀ᵐ h ∂P, S01.criticalChaos h K < ⊤)

/-- L2.18 negative part and variation, pp.26–27, including empty or null K.
from: E2.1, L2.2, U2_18_maximum, X-HRV-circle (or localized ceiling). -/
def L2_18_variation : Prop :=
  ∀ (U : Window) (P : Measure (Fld U)) [IsProbabilityMeasure P], S01.LocalAC U P →
    ∀ K : Set ℂ, IsCompact K → K ⊆ (U : Set ℂ) →
      TendstoInMeasure P (fun ε h => negativeApprox h ε K)
        (𝓝[>] (0 : ℝ)) (fun _ => 0) ∧
      TightAtZero P (fun ε h => variationApprox h ε K)

/-- L2.18 Borel testing, pp.26–27: EVERY FIXED deterministic bounded Borel test
has its own convergence-in-probability assertion. This is not uniform setwise
or total-variation convergence. from: E2.1, L2.2, P2.9, L2_18_variation,
U2_18_smallsets, normalization/restoration of the random scalar. -/
def L2_18_Borel : Prop :=
  ∀ (U : Window) (P : Measure (Fld U)) [IsProbabilityMeasure P], S01.LocalAC U P →
    ∀ f : ℂ → ℝ, Measurable f → HasCompactSupport f → tsupport f ⊆ (U : Set ℂ) →
    (∃ C : ℝ, ∀ z, |f z| ≤ C) →
      (∀ ε > 0, AEMeasurable (fun h => signedTest h ε f) P) ∧
      AEMeasurable (fun h => ∫ z, f z ∂S01.criticalChaos h) P ∧
      TendstoInMeasure P (fun ε h => signedTest h ε f)
        (𝓝[>] (0 : ℝ)) (fun h => ∫ z, f z ∂S01.criticalChaos h)

/-- L2.18 compact restrictions, p.27: countable weak testing on ANY fixed
compact, not merely continuity sets of the limit. from: L2_18_Borel,
L2_18_variation, countable determining-family argument. -/
def L2_18_compact : Prop :=
  ∀ (U : Window) (P : Measure (Fld U)) [IsProbabilityMeasure P], S01.LocalAC U P →
    ∀ K : Set ℂ, IsCompact K → K ⊆ (U : Set ℂ) →
      (∃ φ : ℕ → C(ℂ, ℝ), DeterminesCompact K φ) ∧
      ∀ φ : ℕ → C(ℂ, ℝ), DeterminesCompact K φ →
        (∀ ε > 0, AEMeasurable (fun h => compactTestError h ε K φ (S01.criticalChaos h)) P) ∧
        TendstoInMeasure P (fun ε h => compactTestError h ε K φ (S01.criticalChaos h))
          (𝓝[>] (0 : ℝ)) (fun _ => 0)

/-- L2.18, pp.26–27: signed approximants, deterministic Borel tests and compact
restriction strengthening, with no simultaneous Borel-set quantifier.
from: L2_18_integrability, L2_18_variation, L2_18_Borel, L2_18_compact. -/
def L2_18 : Prop :=
  L2_18_integrability ∧ L2_18_variation ∧ L2_18_Borel ∧ L2_18_compact

end CriticalFK.S02
