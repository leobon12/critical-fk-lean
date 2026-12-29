import CriticalFK.S05Statements1
import CriticalFK.S05DefsTransfer

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.S05

/-- U4.4-strip, p.40. Variance-two radial lifts have the past likelihood
exp(-a m(v)), common translation Haar factors, and the exact split density.
The gauge normalization and finite positive constants are conclusions, and so is
the measurability of field and output.
from: S01.E2_3, S04.L4_4, U4_4_halfplane; X-DMS. -/
def U4_4_strip : Prop :=
  ∀ γ : ℝ, Subcritical γ →
  SFinite (sigmaW γ) ∧ SFinite (sigmaD γ) ∧ Measurable liftField ∧
  (∀ u : ℝ, (sigmaW γ).map (translateLift u) = sigmaW γ ∧
    (sigmaD γ).map (translateLift u) = sigmaD γ) ∧
  (∀ v : ℝ, ∀ A : Set Lift, MeasurableSet[stripPast v] A →
    sigmaD γ A = ∫⁻ l in A, ENNReal.ofReal (Real.exp (-drift γ * l.1 v)) ∂sigmaW γ) ∧
  (((diskQuotient γ).prod volume).map
    (fun p : Lift × ℝ => translateLift p.2 p.1) = sigmaD γ) ∧
  (∃ C : ℝ, 0 < C ∧
    ((sigmaW γ).restrict {l | firstHitGauge 0 l ∈ Ico 0 1}).map
      (fun l => liftField (translateLift (firstHitGauge 0 l) l)) =
        ENNReal.ofReal C • wedgeFieldLaw γ) ∧
  0 < diskConstant γ ∧
  (diskQuotient γ).map (splitOfLift γ) = splitIntensity γ (diskConstant γ) ∧
  ∀ t : ℝ≥0, AEMeasurable (stripOutput γ t) ((sigmaW γ).prod (branchLaw (kappa γ))) ∧
  ∀ f : StripOutput → ℝ≥0∞, Measurable f → OutputInvariant γ f →
    (∫⁻ p, f (stripOutput γ t p) ∂(sigmaW γ).prod (branchLaw (kappa γ))) =
      ∫⁻ o, f o ∂(poissonCuts γ t).prod ((sigmaW γ).map liftField)

/-- U4.4-tail, pp.40–41. Target-normalized maps have exponential errors in
all derivatives, also in reflected edge collars. The smoothed transverse
average converges along integer cutoffs. The final inequality is Jensen,
not pointwise substitution. from: U4_4_strip, U4_4_exploration. -/
def U4_4_tail : Prop :=
  (∀ v : ℝ, 0 < v → (∫ y, tailKernel v y) = 1 ∧
    (∀ y, 0 ≤ tailKernel v y) ∧
    tsupport (tailKernel v) ⊆ Icc (v - 2 / v) (v - 1 / v)) ∧
  ∀ γ : ℝ, Subcritical γ → ∀ t : ℝ≥0,
  ∀ᵐ p ∂(sigmaD γ).prod (branchLaw (kappa γ)),
    Survives (run γ (fieldParent (liftField p.1)) p.2) t →
    (∃ G : ℂ → ℂ, ∃ R : ℝ, ∃ ε : ℝ, 0 < ε ∧
      DifferentiableOn ℂ G {z | R < z.re ∧ -ε < z.im ∧ z.im < Real.pi + ε} ∧
      EqOn G (tailChart γ (liftField p.1) p.2 t)
        {z | R < z.re ∧ z ∈ points quantumStrip} ∧
      ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∃ V : ℝ, ∀ z : ℂ,
        V < z.re → 0 ≤ z.im → z.im ≤ Real.pi →
          ‖iteratedDeriv k (fun w => G w - w) z‖ ≤ C * Real.exp (-z.re)) ∧
    (∀ᶠ n : ℕ in atTop, ∀ y ∈ tsupport (tailKernel n),
      ∀ a ∈ Ioo (0 : ℝ) Real.pi,
        (tailChart γ (liftField p.1) p.2 t ((y : ℂ) + a * Complex.I)).re < n) ∧
    Tendsto (fun n : ℕ => p.1.1 n - smoothedTail γ p t n) atTop (𝓝 0) ∧
    ∀ v ε : ℝ, 0 < v → 0 ≤ ε → |p.1.1 v - smoothedTail γ p t v| ≤ ε →
      Real.exp (-drift γ * p.1.1 v) ≤ Real.exp (drift γ * ε) *
        ∫ y, Real.exp (-drift γ * transverseAverage
          (remainingStrip γ (liftField p.1) p.2 t) y) * tailKernel v y

/-- U4.4-domination, pp.41–42. Domination is for the full marked outputs,
including side, sign and actual pinch, on invariant measurable tests.
from: U4_4_strip, U4_4_tail, U4_4_clock, U4_4_halfplane, S04.L4_5. -/
def U4_4_domination : Prop :=
  ∀ γ : ℝ, Subcritical γ → ∀ t : ℝ≥0,
  ∀ f : StripOutput → ℝ≥0∞, Measurable f → OutputInvariant γ f →
    (∫⁻ o, f o ∂diskOutputMeasure γ t) ≤ ∫⁻ o, f o ∂productOutputMeasure γ t

/-- General finite-projection saturation lemma, p.41 (repair G3).
Equality of infinite total masses is deliberately not a hypothesis.
from: elementary finite-measure uniqueness and sigma-finite exhaustion. -/
def SaturationLemma : Prop :=
  ∀ (X Y : Type) [MeasurableSpace X] [MeasurableSpace Y],
  ∀ α β : Measure X, ∀ p : X → Y, Measurable p → α ≤ β →
    α.map p = β.map p → SigmaFinite (β.map p) → α = β

/-- Exact marked disintegration output of the saturation step. The order of
quantifiers allows the exceptional set of starting splits to depend on the
prescribed deterministic horizon. from: U4_4_saturation. -/
def DeterministicFactorization : Prop :=
  ∀ γ : ℝ, Subcritical γ → ∀ t : ℝ≥0,
    ∀ᵐ z ∂volume.restrict positiveSplits,
      MarkedFactorization γ (pinchExplorationLaw γ z) (fun _ => t) (lengthPast t)

/-- U4.4-saturation, p.41. Restrict both outputs to the SAME unit interval
of the remaining translation gauge. Their entire projected sigma-finite
measures coincide, hence the full invariant marked measures coincide and
can be disintegrated. from: U4_4_domination, U4_4_stable, U4_4_strip. -/
def U4_4_saturation : Prop :=
  SaturationLemma ∧
  (∀ γ : ℝ, Subcritical γ → ∀ t : ℝ≥0,
    AEMeasurable (outputProjection γ t) (gaugedDiskOutput γ t) ∧
    AEMeasurable (outputProjection γ t) (gaugedValidProduct γ t) ∧
    (gaugedDiskOutput γ t).map (outputProjection γ t) = referenceProjection γ t ∧
    (gaugedValidProduct γ t).map (outputProjection γ t) = referenceProjection γ t ∧
    SigmaFinite (referenceProjection γ t) ∧
    (∀ n, referenceProjection γ t (projectionWindow t n) < ⊤) ∧
    (referenceProjection γ t) (⋃ n, projectionWindow t n)ᶜ = 0 ∧
    ∀ f : StripOutput → ℝ≥0∞, Measurable f → OutputInvariant γ f →
      (∫⁻ o, f o ∂gaugedDiskOutput γ t) = ∫⁻ o, f o ∂gaugedValidProduct γ t) ∧
  DeterministicFactorization

/-- P4.6, pp.40–42. Given the surviving LENGTH PAST, actual pinch-marked
children and the post tip/target disk factor into K and J. Component
continuations retain the independent geometric branch kernel; iterating
that kernel gives fresh nested component explorations.
from: U4_4_saturation, U4_4_exploration, S04.L4_5. -/
def P4_6 : Prop := DeterministicFactorization ∧ IndependentFieldRestart ∧ CompleteCLEDecoration

end CriticalFK.S05
