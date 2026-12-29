import CriticalFK.S01StatementsTransfer
import CriticalFK.S01DefsDisintegration

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S01

/-- U2.2-Coupling, p.14: a measurable common product coupling, continuous
radial paths, and the deterministic Lipschitz bound in vector drift.
from: U2_1_Lateral, X-Brownian (Wiener construction). -/
def U2_2_Coupling : Prop :=
  Measurable (fun x : ℝ × ShapeSample × ℝ => radialDeficit x.1 x.2.1 x.2.2) ∧
  Measurable (fun x : ℝ × ShapeSample => cylinderShape x.1 x.2) ∧
  (∀ᵐ ω ∂shapeLaw, ∀ a : ℝ, Continuous (radialDeficit a ω) ∧ radialDeficit a ω 0 = 0) ∧
  (∀ (ω : ShapeSample) (a b t : ℝ),
    |radialDeficit a ω t - radialDeficit b ω t| ≤ |a - b| * |t|) ∧
  IndepFun (fun ω : ShapeSample => ω.1) (fun ω => (ω.2.1, ω.2.2)) shapeLaw ∧
  IndepFun (fun ω : ShapeSample => ω.2.1) (fun ω => (ω.1, ω.2.2)) shapeLaw ∧
  ∀ γ ∈ Ioo (0 : ℝ) 2, ∀ a ≥ 0,
    AEMeasurable (shapeMeasure γ a) shapeLaw ∧
    ∀ᵐ ω ∂shapeLaw, shapeMeasure γ a ω =
      (cylinderChaos γ (lateralField ω)).withDensity
        (fun z => ENNReal.ofReal (Real.exp (-γ * radialDeficit a ω (Real.log ‖z‖))))

/-- U2.2-Reversal, pp.14–15: finite-horizon reversed killed Brownian laws
converge in total variation to the norm of vector-drift Brownian motion.
The zero-drift endpoint is included without division by a; finite K is not the limit law.
from: U2_2_Coupling, X-PY, X-Brownian (killed heat kernel). -/
def U2_2_Reversal : Prop :=
  ∀ a ≥ 0, ∀ T > 0,
    Measurable (radialPath a T) ∧
    (∀ K > 0, Measurable (killingTime a K) ∧ Measurable (reversedKilled a K T)) ∧
    Tendsto (fun K : ℝ => variationDistance (reversedLaw a K T)
      (vectorWiener.map (radialPath a T))) atTop (𝓝 0)

/-- U2.2-Disintegration, p.15: the general height-to-area change of variables
and continuous prescribed-area kernel, with exponent p=2a/γ. This is stated for
arbitrary measurable positive sizes and probability spaces, not just the sphere.
from: U2_2_Reversal, X-DMS, one-dimensional change of variables and Tonelli. -/
def U2_2_Disintegration : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω), IsProbabilityMeasure P →
    ∀ (A : Ω → ℝ) (γ a : ℝ), Measurable A → (∀ᵐ ω ∂P, 0 < A ω) → 0 < γ →
    let p := 2 * a / γ
    ((P.prod (heightIntensity a)).map (fun x => (x.1, Real.exp (γ * x.2) * A x.1))) =
      (P.withDensity (fun ω => ENNReal.ofReal (A ω ^ p))).prod (areaIntensity γ p) ∧
    (positiveFinite (∫⁻ ω, ENNReal.ofReal (A ω ^ p) ∂P) →
      Measurable (areaHeightKernel P A γ p) ∧
      (∀ v > 0, IsProbabilityMeasure (areaHeightKernel P A γ p v) ∧
        ∀ᵐ x ∂areaHeightKernel P A γ p v, Real.exp (γ * x.2) * A x.1 = v) ∧
      ∀ (F : Ω × ℝ → ℝ), Measurable F →
        (∃ C : ℝ, ∀ x, |F x| ≤ C) → (∀ ω, Continuous (fun m => F (ω, m))) →
        ContinuousOn (fun v => ∫ x, F x ∂areaHeightKernel P A γ p v) (Ioi 0))

/-- L2.3, pp.14–15: the ordinary ST2 subcritical sphere after cγ-shift is
the maximum-centered Lγ-power-biased shape, jointly with its normalized area.
from: U2_2_Coupling, U2_2_Reversal, U2_2_Disintegration, L2_4, L2_5, X-DMS, X-PY. -/
def L2_3 : Prop :=
  NearTwo (fun γ =>
    IsProbabilityMeasure (tiltedShapeLaw γ) ∧
    (∀ᵐ ω ∂shapeLaw, positiveFinite (L_gamma γ ω)) ∧
    positiveFinite (tiltNormalizer γ) ∧
    AEMeasurable (centeredPlaneField γ) (tiltedShapeLaw γ) ∧
    ((ST2.ordinarySphere γ).map (fun h =>
      (shift h (ST2.cGamma γ), ST2.originalArea γ h))) =
      ((tiltedShapeLaw γ).map (fun ω => (centeredPlaneField γ ω,
        ((L_gamma γ ω)⁻¹ • shapeMeasure γ (drift γ) ω).map pt))))

/-- E2.3, p.14: the exact normalized density, shifted cylinder representative,
and its γ-area total 2(2−γ). from: L2_3. -/
def E2_3 : Prop :=
  NearTwo (fun γ =>
    tiltPower γ = 4 / γ ^ 2 - 1 ∧ 0 < tiltPower γ ∧
    IsProbabilityMeasure (tiltedShapeLaw γ) ∧ positiveFinite (tiltNormalizer γ) ∧
    (∀ ω, tiltDensity γ ω = (L_gamma γ ω) ^ (4 / γ ^ 2 - 1) /
      ∫⁻ x, (L_gamma γ x) ^ (4 / γ ^ 2 - 1) ∂shapeLaw) ∧
    (∀ᵐ ω ∂shapeLaw,
      positiveFinite (L_gamma γ ω) ∧
      cylinderField γ ω = shift (cylinderShape (drift γ) ω)
        (-Real.log (L_gamma γ ω).toReal / γ) ∧
      MoT.qArea γ (chargedCylinder (ST2.QGamma γ) (cylinderField γ ω)) univ =
        ENNReal.ofReal (2 * (2 - γ)) ∧
      cylinderChaos γ (cylinderField γ ω) =
        (L_gamma γ ω)⁻¹ • shapeMeasure γ (drift γ) ω))

/-- L2.4, pp.15–16: one positive fractional moment uniformly near two,
for the Dirichlet half-disk and every translated lateral unit strip.
from: E2_1, U2_1_Shift, U2_1_Lateral, X-GFF, X-Gaussian. -/
def L2_4 : Prop :=
  ∃ γ₀ ∈ Ioo (Real.sqrt 2) 2, ∃ s ∈ Ioo (0 : ℝ) 1, ∃ C > 0,
    ∀ γ ∈ Ioo γ₀ 2,
      Moment (diskLaw 0 1) s (fun h => normalizedChaos γ h (Metric.ball 0 (1 / 2))) ≤
        ENNReal.ofReal C ∧
      ∀ k : ℤ, Moment shapeLaw s (fun ω =>
        cylinderChaos γ (lateralField ω) (cylinderSlab k (k + 1))) ≤ ENNReal.ofReal C

/-- E2.4, p.16: uniform k^(−3/2) radial unit-interval estimate on both halves,
also uniform over every compact positive b-interval.
from: U2_2_Coupling, X-Brownian (3D heat density and unit-increment supremum). -/
def E2_4 : Prop :=
  ∀ b₀ > 0, ∀ b₁ ≥ b₀, ∃ C > 0, ∀ b ∈ Icc b₀ b₁,
    ∀ a ∈ Icc (0 : ℝ) 1, ∀ k : ℕ, 1 ≤ k →
      (∫ ω, Real.exp (-b * radialInf a ω k (k + 1)) ∂shapeLaw) ≤
        C * (k : ℝ) ^ (-3 / 2 : ℝ) ∧
      (∫ ω, Real.exp (-b * radialInf a ω (-(k : ℝ) - 1) (-(k : ℝ))) ∂shapeLaw) ≤
        C * (k : ℝ) ^ (-3 / 2 : ℝ)

/-- U2.3-Tail, p.16: uniform K^(−1/2) fractional tail bound for the varying
drift, zero drift, and critical mass; the constants precede γ and K.
from: L2_4, E2_4. -/
def U2_3_Tail : Prop :=
  ∃ γ₀ ∈ Ioo (Real.sqrt 2) 2, ∃ s ∈ Ioo (0 : ℝ) 1, ∃ C > 0,
    ∀ K : ℝ, 2 ≤ K →
      (∀ γ ∈ Ioo γ₀ 2,
        Moment shapeLaw s (fun ω => shapeMeasure γ (drift γ) ω (cylinderTail K)) ≤
          ENNReal.ofReal (C * K ^ (-1 / 2 : ℝ)) ∧
        Moment shapeLaw s (fun ω => shapeMeasure γ 0 ω (cylinderTail K)) ≤
          ENNReal.ofReal (C * K ^ (-1 / 2 : ℝ))) ∧
      Moment shapeLaw s (fun ω => criticalCylinderMeasure ω (cylinderTail K)) ≤
        ENNReal.ofReal (C * K ^ (-1 / 2 : ℝ))

/-- U2.3-Tilt, p.16: a general vanishing-power tilt lemma for any probability
space. Positive finite limiting masses and one uniform positive moment imply L¹
convergence of both raw and normalized densities, hence total variation.
from: U2_3_Tail (application only), uniform integrability. -/
def U2_3_Tilt : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω), IsProbabilityMeasure P →
    ∀ (X : ℕ → Ω → ℝ) (Y : Ω → ℝ) (p : ℕ → ℝ),
    (∀ n, Measurable (X n) ∧ ∀ᵐ ω ∂P, 0 < X n ω) →
    Measurable Y → (∀ᵐ ω ∂P, 0 < Y ω) →
    TendstoInMeasure P X atTop Y → (∀ n, 0 ≤ p n) → Tendsto p atTop (𝓝 0) →
    (∃ (s : ℝ), 0 < s ∧ ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ n,
      ∫⁻ ω, ENNReal.ofReal (X n ω ^ s) ∂P ≤ C) →
    Tendsto (fun n => ∫ ω, |X n ω ^ p n - 1| ∂P) atTop (𝓝 0) ∧
    (∀ᶠ n in atTop, Integrable (fun ω => X n ω ^ p n) P ∧
      0 < ∫ ω, X n ω ^ p n ∂P ∧ IsProbabilityMeasure (powerBias P (X n) (p n))) ∧
    Tendsto (fun n => ∫ ω, |X n ω ^ p n / (∫ x, X n x ^ p n ∂P) - 1| ∂P)
      atTop (𝓝 0) ∧
    Tendsto (fun n => variationDistance (powerBias P (X n) (p n)) P) atTop (𝓝 0)

end CriticalFK.S01
