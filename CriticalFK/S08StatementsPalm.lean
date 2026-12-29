import CriticalFK.S08DefsChain

/-! Proposition ledger for pp.66–69. Every declaration is a proposition,
not an assumed theorem. G1–G5 repairs are stated explicitly. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.S08

/-- P5.9, pp.66–71: the prescribed critical sphere's actual cuts have the
specified disk-pair density, uniform phase and independent interior CLEs;
positive-density mixing gives the all-area measure class.
from: P5_9a, P5_9b, P5_9c, P5_9d, P5_9e, P5_9f, P5_9g, ST2.T1_1. -/
def P5_9 : Prop := CriticalCutIdentity ∧ ScaledCutIdentity ∧ AllAreaClass

/-- Supplementary construction obligation for the missing subcritical CLE
family interface (ST3 currently defines the endpoint only).
from: X_SWLoopSoup, X_KWSphere. -/
def U5_9_CLE_family : Prop :=
  ∃ ν νdisk : ℝ → Measure ST3.LoopCollection, SimpleCLEFamily ν νdisk

/-- P5.9a, pp.66–67: subcritical counting cuts, with the extra factor
2v(1-v) under two independent area marks. Conditional disk kernels exist
only almost everywhere in area. No conditioning at total area exactly one.
from: S01.L2_3, ST2.E2_3, S04.L4_1, S05.P4_6,
X_AHSLoop, X_ACSWLoop, X_DMS, X_AGArea. -/
def P5_9a : Prop :=
  (∀ γ s : ℝ, S04.Subcritical γ → 0 < s →
    IsAreaDisintegration (S04.diskLaw γ s) diskArea
      (S04.diskAreaLaw (S04.shape γ) s) (diskAreaKernel γ s)) ∧
  ∀ ν νdisk, SimpleCLEFamily ν νdisk → ∀ γ, S04.Subcritical γ →
    0 < cutConstant ν νdisk γ ∧
    CutIdentity γ (cutConstant ν νdisk γ) (ST2.subcriticalLaw γ)
      (ν (γ ^ 2)) (νdisk (γ ^ 2)) ∧
    ∃ J : Measure CutRecord,
      J.map Prod.fst =
        (decoratedLoopPalm (ST2.subcriticalLaw γ) (ν (γ ^ 2))).withDensity
          (fun x => separationWeight (sideArea (forgetPalm x))) ∧
      J.map (fun r => (r.2.1, r.2.2.2)) =
        decoratedPairLaw (separatedQuantumPairLaw γ (cutConstant ν νdisk γ))
          (νdisk (γ ^ 2)) ∧
      (∀ᵐ r ∂J, r.Valid γ)

/-- P5.9b, pp.67–68: translation Campbell disintegration, inverse mean-gap
intensity, uniform exponential spans and compact-open normalized-map limit.
Repair G1: no independence of a stopping generation and radius drops.
from: ST2.E2_3, X_KWSphere, X_SSWRadii, X_SWLoopSoup, X_Koebe. -/
def P5_9b : Prop := ∀ ν νdisk, SimpleCLEFamily ν νdisk →
  (∀ κ ∈ Ioc (8 / 3 : ℝ) 4,
    IsProbabilityMeasure (chainShapeLaw (ν κ)) ∧ 0 < chainIntensity (ν κ) ∧
    chainCampbell (ν κ) = ENNReal.ofReal (chainIntensity (ν κ)) •
      volume.prod (chainShapeLaw (ν κ)) ∧
    Integrable (fun a : ChainShape => a.2.2) (chainShapeLaw (ν κ)) ∧
    chainIntensity (ν κ) = (∫ a, a.2.2 ∂chainShapeLaw (ν κ))⁻¹ ∧
    (∀ᵐ a ∂chainShapeLaw (ν κ), 0 ≤ a.2.1 ∧ 0 < a.2.2)) ∧
  (∃ κ₀ b C : ℝ, 8 / 3 < κ₀ ∧ κ₀ < 4 ∧ 0 < b ∧ 0 < C ∧
    ∀ κ ∈ Ioc κ₀ 4,
      (∫⁻ a, ENNReal.ofReal (Real.exp (b * a.2.1)) ∂chainShapeLaw (ν κ)) ≤
        ENNReal.ofReal C) ∧
  (∀ κ : ℕ → ℝ, (∀ n, κ n ∈ Ioo (8 / 3 : ℝ) 4) →
    Tendsto κ atTop (𝓝 4) →
    S03.WeakLimit (fun n => (chainShapeLaw (ν (κ n))).map Prod.fst)
      ((chainShapeLaw (ν 4)).map Prod.fst)) ∧
  (∫ a, a.2.2 ∂chainShapeLaw (ν 4)) = Real.pi ^ 2 ∧
  Tendsto (fun κ => chainIntensity (ν κ)) (𝓝[<] 4) (𝓝 (1 / Real.pi ^ 2))

/-- P5.9c, p.68: compare the two logarithmic small-area count coefficients,
then take the endpoint of the constant. The count limit is ONLY subcritical.
from: P5_9a, P5_9b, S01.L2_4, S01.L2_5, ST2.E2_3, ST2.SubcriticalSetupAll, S33.EndsAreSamples,
X_SSWRadii. -/
def P5_9c : Prop := ∀ ν νdisk, SimpleCLEFamily ν νdisk →
  (∀ γ, S04.Subcritical γ →
    let r := S04.shape γ
    let C := cutConstant ν νdisk γ
    let μ := separatedPalm (loopPalm (ST2.subcriticalLaw γ) (ν (γ ^ 2)))
    (∀ ε ∈ Ioo (0 : ℝ) (1 / 2), μ {x | sideArea x ∈ Icc ε (1 - ε)} < ⊤) ∧
    Tendsto (fun ε : ℝ => (μ {x | sideArea x ∈ Icc ε (1 - ε)}).toReal /
      Real.log (1 / ε)) (𝓝[>] 0)
      (𝓝 (2 * C * Real.Gamma (r - 1) / Real.Gamma r ^ 2)) ∧
    2 * C * Real.Gamma (r - 1) / Real.Gamma r ^ 2 =
      2 * chainIntensity (ν (γ ^ 2)) / (γ * S01.drift γ) ∧
    C = normalizedPalmConstant r (chainIntensity (ν (γ ^ 2)))) ∧
  Tendsto (cutConstant ν νdisk) (𝓝[<] 2) (𝓝 criticalPalmConstant)

/-- P5.9d, pp.68–69: actual Palm seam perimeter cannot disappear at zero.
Repairs G2–G3: ALL inverse moments are additional conclusions; one q and p*
work uniformly near criticality, and gamma is sent to 2 BEFORE p to zero.
Independence is asserted only under the untilted product law.
from: P5_9a, P5_9b, P5_9c, S01.L2_4, S01.L2_5, S04.L4_1, X_GaussianBasic. -/
def P5_9d : Prop := ∀ ν νdisk, SimpleCLEFamily ν νdisk →
  (∀ q : ℝ, 0 < q → ∃ γ₀ C : ℝ, γ₀ < 2 ∧ 0 < C ∧
    ∀ γ ∈ Ioc γ₀ 2,
      (∫⁻ ω, ENNReal.ofReal ((totalCylinderArea γ ω) ^ (-q)) ∂S01.shapeLaw) ≤
        ENNReal.ofReal C) ∧
  (∃ p₀ γ₀ C : ℝ, 0 < p₀ ∧ γ₀ < 2 ∧ 0 < C ∧
    ∀ γ ∈ Ioc γ₀ 2,
      (∫⁻ x, ENNReal.ofReal ((lateralLength γ x.1 x.2) ^ p₀)
        ∂palmShapeInput (ν (γ ^ 2))) ≤ ENNReal.ofReal C) ∧
  (∀ γ, S04.Subcritical γ ∨ γ = 2 →
    ProbabilityTheory.IndepFun
      (fun x : S01.ShapeSample × ChainShape => (lateralLength γ x.1 x.2, x.2.2.1))
      (fun x : S01.ShapeSample × ChainShape => (x.1.1, x.1.2.1))
      (palmShapeInput (ν (γ ^ 2))) ∧
    ∀ t : ℝ, ∀ᵐ x ∂palmShapeInput (ν (γ ^ 2)),
      lateralLength γ x.1 x.2 * (totalCylinderArea γ x.1) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-γ / 2 * radialExtreme true γ t x.2.2.1 x.1) ≤
        seamLength γ t x.1 x.2 ∧
      seamLength γ t x.1 x.2 ≤
        lateralLength γ x.1 x.2 * (totalCylinderArea γ x.1) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-γ / 2 * radialExtreme false γ t x.2.2.1 x.1)) ∧
  (∃ q pstar γ₀ C : ℝ, 1 < q ∧ q < 3 / 2 ∧ 0 < pstar ∧ γ₀ < 2 ∧ 0 < C ∧
    ∀ γ ∈ Ioo γ₀ 2, ∀ p ∈ Ioc (0 : ℝ) pstar, ∀ T : ℝ,
      momentIntegrand γ p T (ν (γ ^ 2)) ≤ C * (1 + |T|) ^ (-3 / (2 * q))) ∧
  (∀ γ : ℕ → ℝ, EndpointSequence γ → ∀ ρ : Measure ℝ,
    S03.WeakLimit
      (fun n => (palmShapeInput (ν (γ n ^ 2))).map
        (fun x => lateralLength (γ n) x.1 x.2)) ρ →
    IsProbabilityMeasure ρ ∧ ρ (Ioi 0) = 1 ∧
    ∀ T : ℝ, T ≠ 0 →
      limsup (fun p : ℝ => limsup
        (fun n => momentIntegrand (γ n) p T (ν (γ n ^ 2))) atTop) (𝓝[>] 0) ≤
          (ρ (Ioi 0)).toReal * greenIntegrand T) ∧
  (∫ T : ℝ, greenIntegrand T) = 4 ∧
  (∀ K ε : ℝ, 0 < K → 0 < ε → ∃ c C γ₀ : ℝ,
    0 < c ∧ c < C ∧ γ₀ < 2 ∧ ∀ γ ∈ Ioo γ₀ 2,
      seamCampbell γ (ν (γ ^ 2)) {x | |x.1| ≤ K ∧ x.2 ∉ Icc c C} ≤
        ENNReal.ofReal ε) ∧
  (∀ c C : ℝ, 0 < c → c < C → ∃ γ₀ < (2 : ℝ),
    ∀ ε : ℝ, 0 < ε → ∃ K > (0 : ℝ), ∀ γ ∈ Ioo γ₀ 2,
      seamCampbell γ (ν (γ ^ 2)) {x | K < |x.1| ∧ x.2 ∈ Icc c C} ≤
        ENNReal.ofReal ε)

/-- Named analytic substep of P5.9d: exact separated perimeter moments.
from: P5_9c, S04.areaDensity, gamma/beta integration. -/
def U5_9_moments : Prop := ∀ r C p : ℝ, 1 ≤ r → 0 < C → 0 < p →
  (∫⁻ sv, ENNReal.ofReal (sv.1 ^ p) ∂separatedParameterLaw r C) =
    ENNReal.ofReal (C * Real.Gamma (r + p / 2 - 1) / Real.Gamma r ^ 2 *
      Real.Gamma (p / 2) ^ 2 / Real.Gamma p)

/-- Measurability and total-choice obligations used throughout the Palm proof.
from: X_RiemannMapping, X_KWSphere, S04.L4_1. -/
def U5_9_measurable : Prop :=
  Measurable loopCounting ∧ Measurable sideArea ∧ Measurable logRadius ∧
  Measurable normalizedMap ∧ Measurable loopSpan ∧
  (∀ γ, S04.Subcritical γ ∨ γ = 2 → Measurable (diskAreaKernel γ)) ∧
  ∀ s : ℝ, 0 < s → IsAreaDisintegration (S04.criticalDisk s) diskArea
    (S04.diskAreaLaw 1 s) (diskAreaKernel 2 s)

end CriticalFK.S08
