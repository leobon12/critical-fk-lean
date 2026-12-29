import CriticalFK.S01StatementsLimit
import CriticalFK.S01StatementsSampling
import CriticalFK.S01DefsLocalLaws

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S01

/-- L2.7, pp.17–18: independently translated shapes have finite-slab and
finite-joint-patch absolute continuity modulo constants, critical and subcritical.
The translation is integrated out, never fixed or conditioned on afterwards.
from: E2_3, E2_5, U2_2_Coupling, X-Pitman, X-Brownian, X-CM. -/
def L2_7 : Prop :=
  (∀ q : ℝ → ℝ, SmoothTranslationDensity q →
    IsProbabilityMeasure (translatedLaw shapeLaw q) ∧
    AEMeasurable translatedCriticalField (translatedLaw shapeLaw q) ∧
    FiniteSlabAC (translatedFieldLaw shapeLaw criticalCylinderField q)) ∧
    NearTwo (fun γ => ∀ q : ℝ → ℝ, SmoothTranslationDensity q →
      AEMeasurable (fun x : ShapeSample × ℝ => translateCylinder x.2 (cylinderField γ x.1))
        (translatedLaw (tiltedShapeLaw γ) q) ∧
      FiniteSlabAC (translatedFieldLaw (tiltedShapeLaw γ) (cylinderField γ) q))

/-- U2.5-DerivativeCylinder, p.18: the original maximum-centered cylinder
area is its derivative chaos in every flat chart; additive mass and negative
derivative mass vanish and local signed variation is tight. This does not assert
untranslated finite-slab Gaussian AC.
from: L2_5, L2_7, L2_2, U2_1_Ceiling, U2_1_Shift. -/
def U2_5_DerivativeCylinder : Prop :=
  (∀ᵐ ω ∂shapeLaw,
    criticalChaos (chargedCylinder 2 (criticalCylinderField ω)) = normalizedCylinderArea ω) ∧
  ∀ V : Window, InjOn Complex.exp (points V) →
    AEMeasurable (fun ω => cylinderChart V (criticalCylinderField ω)) shapeLaw ∧
    AEMeasurable (fun ω => pullArea V Complex.exp (normalizedCylinderArea ω)) shapeLaw ∧
    (∀ φ : C(ℂ, ℝ), TestIn V φ →
      (∀ ε > 0, AEMeasurable (fun ω =>
        derivativePair (cylinderChart V (criticalCylinderField ω)) ε φ) shapeLaw) ∧
      TendstoInMeasure shapeLaw
        (fun ε ω => derivativePair (cylinderChart V (criticalCylinderField ω)) ε φ)
        (𝓝[>] (0 : ℝ))
        (fun ω => ∫ z, φ z ∂pullArea V Complex.exp (normalizedCylinderArea ω)) ∧
      TendstoInMeasure shapeLaw
        (fun ε ω => additivePair (cylinderChart V (criticalCylinderField ω)) ε φ)
        (𝓝[>] (0 : ℝ)) (fun _ => 0)) ∧
    ∀ K : Set ℂ, IsCompact K → K ⊆ points V →
      TendstoInMeasure shapeLaw
        (fun ε ω => negativePair (cylinderChart V (criticalCylinderField ω)) ε K)
        (𝓝[>] (0 : ℝ)) (fun _ => 0) ∧
      TightAtZero shapeLaw
        (fun ε ω => variationPair (cylinderChart V (criticalCylinderField ω)) ε K)

/-- U2.5-NullSets, pp.18–19: every fixed deterministic Lebesgue-null set has
zero critical area almost surely. The bounded expectation measure is absolutely
continuous even though unnormalized critical mass has no finite first moment.
The null-set quantifier precedes the almost-sure quantifier.
from: L2_2, E2_2, X-GFF (translation invariance modulo constants and Tonelli). -/
def U2_5_NullSets : Prop :=
  (∀ (z : ℂ) (r : ℝ), 0 < r → ∀ K : Set ℂ,
    IsCompact K → K ⊆ Metric.ball z r →
      boundedMeanMeasure (diskLaw z r) criticalChaos K ≪ volume ∧
      ∀ N : Set ℂ, MeasurableSet N → N ⊆ K → volume N = 0 →
        ∀ᵐ h ∂diskLaw z r, criticalChaos h N = 0) ∧
  ∀ (U : Window) (P : Measure (Fld U)), IsProbabilityMeasure P → LocalAC U P →
    ∀ K : Set ℂ, IsCompact K → K ⊆ points U →
      boundedMeanMeasure P criticalChaos K ≪ volume ∧
      ∀ N : Set ℂ, MeasurableSet N → N ⊆ K → volume N = 0 →
        ∀ᵐ h ∂P, criticalChaos h N = 0

/-- L2.8, pp.18–19, REPAIRED: separated samples and joint observations have
product-reference AC only after retaining the independent translation of L2.7.
The event is restricted, not conditioned on; zero-probability sampling patches
therefore give the zero measure. Observations use ONE joint GFF reference.
from: L2_7, U2_5_DerivativeCylinder, U2_5_NullSets, U2_1_Shift, X-GFF. -/
def L2_8 : Prop :=
  (∀ q : ℝ → ℝ, SmoothTranslationDensity q → ∀ k : ℕ, 1 ≤ k → ∀ m : ℕ,
    ∀ (U : Fin k → Set ℂ) (D : Fin k → Window) (V : Fin m → Window)
      (ρ : ∀ j, Test (V j)), SeparatedPatches U D V →
    (∀ j, (∫ z : ℂ, ρ j z) = 1) →
      Measurable (sampleKernel k translatedCriticalArea) ∧
      IsProbabilityMeasure (observationSampleLaw k m q V ρ) ∧
      ((observationSampleLaw k m q V ρ).restrict {x | ∀ i, x.2 i ∈ U i}) ≪
        (observationReference V ρ).prod
          (Measure.pi (fun i => cylinderLebesgue.restrict (U i)))) ∧
      NearTwo (fun γ => ∀ q : ℝ → ℝ, SmoothTranslationDensity q →
        ∀ k : ℕ, 1 ≤ k → ∀ m : ℕ,
        ∀ (U : Fin k → Set ℂ) (D : Fin k → Window) (V : Fin m → Window)
          (ρ : ∀ j, Test (V j)), SeparatedPatches U D V →
        (∀ j, (∫ z : ℂ, ρ j z) = 1) →
        ((translatedObservationSampleLaw (tiltedShapeLaw γ) (cylinderField γ)
          (subcriticalNormalizedArea γ) k m q V ρ).restrict {x | ∀ i, x.2 i ∈ U i}) ≪
            (observationReference V ρ).prod
              (Measure.pi (fun i => cylinderLebesgue.restrict (U i))))

/-- P2.9, p.19: ST2.Pcrit has local Gaussian AC, its named field-measurable
unit derivative area, no atoms, full support, fixed and sampled charge-two rules,
and a non-Dirac field marginal. The fixed-chart statement below includes arbitrary
conformal chart changes, not only Möbius automorphisms.
from: P2_6, L2_8, L2_2, E2_2, U2_5_DerivativeCylinder, U2_4_Resampling. -/
def P2_9 : Prop :=
  LocalAC sampledPlaneWindow sampledPlaneLaw ∧
  ST2.AreaRealization ST2.Pcrit ST2.criticalArea ∧
  (∀ H : ST2.HMinusOne, fieldMarginal ST2.Pcrit ≠ Measure.dirac H) ∧
  ST2.Nondegenerate ST2.Pcrit ∧
  (∀ᵐ s ∂(ST2.Pcrit : Measure ST2.State),
    (criticalChaos (restrictField sampledPlaneWindow (ST2.localField 2 s.1))).map pt =
      (ST2.criticalArea s.1).restrict ST2.punctured) ∧
  ∀ (U V : Window), U ≤ sampledPlaneWindow → ∀ f : ℂ → ℂ, MoT.ConfOnto f V U →
    ∀ᵐ s ∂(ST2.Pcrit : Measure ST2.State),
      (criticalChaos (MoT.chg 2 V f (restrictField U (ST2.localField 2 s.1)))).map f =
        criticalChaos (restrictField U (ST2.localField 2 s.1))

end CriticalFK.S01
