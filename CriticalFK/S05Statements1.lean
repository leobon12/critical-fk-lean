import CriticalFK.S05DefsStrip
import CriticalFK.S05DefsGeometry
import CriticalFK.S05StatementsCLECoupling

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.S05

/-- U4.4-exploration, p.39. The symmetric PV branch has continuous full trace
and CPI; excursions are simple loop tours with symmetric independent signs.
Countably many targets couple up to separation, with actual residual CLE
component laws and independent fresh nested layers. No legal-force κ−6 kernel
is substituted. from: S04.L4_5; X-MSW-percolations. -/
def U4_4_exploration : Prop :=
  IndependentFieldRestart ∧ CompleteCLEDecoration ∧
  ∀ γ : ℝ, Subcritical γ →
    IsSquaredBessel (3 - 8 / kappa γ) (squaredBessel (3 - 8 / kappa γ)) ∧
    IsProbabilityMeasure (branchLaw (kappa γ)) ∧
    AEMeasurable (branchGeometry (kappa γ)) (branchSampleLaw (kappa γ)) ∧
    (∀ᵐ b ∂branchSampleLaw (kappa γ),
      (∀ t, Tendsto (fun ε => pvApprox b ε t) (𝓝[>] 0)
        (𝓝 (pvIntegral b t))) ∧
      Continuous (fullTrace (kappa γ) b) ∧ Continuous (trunkTrace (kappa γ) b) ∧
      InteractingSLE.IsGeneratingTrace (branchDriver (kappa γ) b) ⊤
        (fullTrace (kappa γ) b) ∧
      ∀ n s t, excursionInterval b n = some (s, t) →
        IsLoopTour (fullTrace (kappa γ) b) s t ∧
        ∀ u ∈ Icc s t, (branchGeometry (kappa γ) b).clock u =
          (branchGeometry (kappa γ) b).clock s) ∧
    CountableTargetCoupling (kappa γ)

/-- U4.4-halfplane, pp.39–40. Four independent marked Poisson families and
an independent fresh weight-two wedge. The joint Laplace identity uses
invariant disk tests, retaining every actual pinch; it does not assert that
arbitrary embedded fields have the standard embedding law. The output is an a.e.
measurable function of field and branch, so the integrals are not lower integrals.
from: X-MSW-LQG, X-DMS. -/
def U4_4_halfplane : Prop :=
  ∀ γ : ℝ, Subcritical γ →
  IsProbabilityMeasure (wedgeExperiment γ) ∧
  ((wedgeExperiment γ).map (fun p => recordPair γ
    (pinchRun γ (fieldParent p.1) p.2))) = stableLaw γ ∧
  ∀ t : ℝ≥0, AEMeasurable (fieldOutput γ t) (wedgeExperiment γ) ∧
  ∀ F : S04.StripField → ℝ≥0∞,
  Measurable F → WedgeInvariant γ F → (∀ h, F h ≤ 1) →
  ∀ f : Bool × Bool → (ℝ × ℝ × D) → ℝ≥0∞,
  (∀ j, Measurable (f j)) →
  (∀ j s l, RootInvariant γ (fun d => f j (s, l, d))) →
  (∫⁻ p, F (remainingStrip γ p.1 p.2 t) *
      ∏ j : Bool × Bool, expMinus (∫⁻ a, f j a
        ∂familyCuts (pinchRun γ (fieldParent p.1) p.2) t j.1 j.2)
    ∂wedgeExperiment γ) =
    (∫⁻ h, F h ∂wedgeFieldLaw γ) *
      ∏ j : Bool × Bool, expMinus (∫⁻ a in {a : ℝ × ℝ × D | a.1 ≤ t},
        1 - expMinus (f j a) ∂markedIntensity γ (K γ) j.2)

/-- U4.4-stable, p.40. The independent centered stable pair has the exact
signed Lévy densities; the disk surviving-prefix law is the unnormalized
h-transform with exponent 1+r. Drift for truncation at 1 is retained.
from: U4_4_halfplane; X-MSW-LQG, X-Kammerer. -/
def U4_4_stable : Prop :=
  ∀ γ : ℝ, Subcritical γ → StableSpecification γ ∧
    (∀ t : ℝ≥0, ∀ᵐ z ∂volume.restrict positiveSplits,
      ((pinchExplorationLaw γ z).restrict {e | Survives e t}).map
        (fun e => stoppedPath e.lengths t) = survivingStableLaw γ z t) ∧
    ∀ δ R : ℝ, 0 < δ → δ < R → ∀ z : Split,
    (∀ i, sideValue z i ∈ Icc δ R) →
    ∀ w : LengthPath, ∀ t : ℝ≥0, positiveThrough z t w →
    (∀ i, sideValue (z + w.val t) i ∈ Icc δ R) →
      ENNReal.ofReal ((δ / R) ^ (1 + index γ)) ≤ hWeight γ z t w ∧
      hWeight γ z t w ≤ ENNReal.ofReal ((R / δ) ^ (1 + index γ))

/-- U4.4-clock, pp.40,42. Both-side completed positive bin counts recover the
same clock in wedge and disk, including local observability of all retained
outputs. The test before v may use the entire independent geometry, but only
the field before v. from: U4_4_halfplane, U4_4_stable, S04.L4_5. -/
def U4_4_clock : Prop :=
  ∀ γ : ℝ, Subcritical γ →
  (∀ ε : ℕ → ℝ, (∀ n, 0 < ε n) → Antitone ε →
    Tendsto ε atTop (𝓝 0) → Summable (fun n => ε n ^ index γ) →
    (∀ᵐ p ∂wedgeExperiment γ, ∀ s t : ℝ≥0, s ≤ t →
      Tendsto (fun n => positiveCount
        (pinchRun γ (fieldParent p.1) p.2).offspring s t (ε n) /
        countRate γ (ε n)) atTop (𝓝 ((t : ℝ) - s))) ∧
    ∀ᵐ z ∂volume.restrict positiveSplits, ∀ᵐ e ∂pinchExplorationLaw γ z,
      ∀ s t : ℝ≥0, s ≤ t → Survives e t →
      Tendsto (fun n => positiveCount e.offspring s t (ε n) / countRate γ (ε n))
        atTop (𝓝 ((t : ℝ) - s))) ∧
  (∀ P ∈ ({sigmaW γ, sigmaD γ} : Set (Measure Lift)),
    ∀ᵐ p ∂P.prod (branchLaw (kappa γ)),
      Monotone (quantumClock γ (fieldParent (liftField p.1)) p.2) ∧
      Continuous (quantumClock γ (fieldParent (liftField p.1)) p.2) ∧
      ∀ n a b, p.2.excursion n = some (a, b) → ∀ u ∈ Icc a b,
        quantumClock γ (fieldParent (liftField p.1)) p.2 u =
          quantumClock γ (fieldParent (liftField p.1)) p.2 a) ∧
  ∀ t : ℝ≥0, ∀ K : ℝ, ∀ f : StripOutput → ℝ≥0∞,
    Measurable[MeasurableSpace.prod inferInstance (fieldPast K)] f →
    OutputInvariant γ f →
    ∃ A : ℕ → Set (Lift × Geometry),
      (∀ n : ℕ, MeasurableSet[MeasurableSpace.prod (stripPast n) inferInstance] (A n)) ∧
      (∀ n : ℕ, Measurable[MeasurableSpace.prod (stripPast n) inferInstance]
        ((A n).indicator (f ∘ stripOutput γ t))) ∧
      (∀ n p, p ∈ A n → Survives (run γ (fieldParent (liftField p.1)) p.2) t) ∧
      ∀ P ∈ ({sigmaW γ, sigmaD γ} : Set (Measure Lift)),
        ∀ᵐ p ∂P.prod (branchLaw (kappa γ)),
          Survives (run γ (fieldParent (liftField p.1)) p.2) t →
            ∀ᶠ n in atTop, p ∈ A n

end CriticalFK.S05
