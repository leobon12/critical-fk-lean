import CriticalFK.S01DefsEstimates

/-! Named proof obligations, not assumed theorems. Dependency names occur only in comments. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S01

/-- U2.1-Lateral, p.11: the stationary lateral GFF is a round H⁻¹ scalar,
with finite second norm moment and zero angular-average mode.
from: X-GFF (spectral construction and zero capacity of the poles). -/
def U2_1_Lateral : Prop :=
  MoT.IsGaussField ⊤ MoT.latC lateralLaw ∧
  (∀ a : ℂ, a ≠ 0 → lateralLaw.map (MoT.S03F1.comp ⊤ (fun z => a * z)) = lateralLaw) ∧
  Measurable (fun h : PlaneField => ST2.scalarize 0 h) ∧
  (∀ᵐ h ∂lateralLaw, ST2.RepresentsScalar (ST2.scalarize 0 h) h) ∧
  Integrable (fun h : PlaneField => ‖ST2.scalarize 0 h‖ ^ 2) lateralLaw ∧
  ∀ φ : PlaneTest, (∀ (a z : ℂ), ‖a‖ = 1 → φ (a * z) = φ z) →
    ∀ᵐ h ∂lateralLaw, h φ = 0

/-- U2.1-Subcritical, p.11: dyadic a.s. circle chaos, unrestricted-radius
convergence in probability, continuous Weyl addition, and fixed conformal covariance.
Repair: no unrestricted almost-sure-radius assertion is inferred from DS.
from: X-DS, X-GFF (the full-radius approximation comparison). -/
def U2_1_Subcritical : Prop :=
  ∀ (z : ℂ) (r : ℝ), 0 < r →
  GFF (diskLaw z r) id 0 ∧ ∀ γ ∈ Ioo (0 : ℝ) 2,
    Measurable (MoT.qArea γ (U := diskWindow z r)) ∧
    (∀ᵐ h ∂diskLaw z r,
      dyadicVague (points (diskWindow z r)) (localArea γ h) (MoT.qArea γ h) ∧
      GoodChaos (diskWindow z r) (MoT.qArea γ h) ∧
      ∀ F : ℂ → ℝ, ContinuousOn F (points (diskWindow z r)) →
        MoT.qArea γ (h + regular (diskWindow z r) F) =
          (MoT.qArea γ h).withDensity (fun w => ENNReal.ofReal (Real.exp (γ * F w)))) ∧
    LocalWeakInProbability (diskLaw z r) (𝓝[>] (0 : ℝ)) (diskWindow z r)
      (fun ε h => localArea γ h ε) (MoT.qArea γ) ∧
    ∀ (V : Window) (f : ℂ → ℂ), MoT.ConfOnto f V (diskWindow z r) →
      ∀ᵐ h ∂diskLaw z r, (MoT.qArea γ (MoT.chg γ V f h)).map f = MoT.qArea γ h

/-- U2.1-CirclePotential, p.11: uniform-circle logarithmic potential, including
the integrable singularity when |z|=ε. from: X-GFF (elementary potential theory). -/
def U2_1_CirclePotential : Prop :=
  ∀ (ε : ℝ), 0 < ε → ∀ z : ℂ,
    IntegrableOn (fun θ : ℝ => -Real.log ‖z - (ε : ℂ) * Complex.exp (θ * Complex.I)‖)
      (Icc 0 (2 * Real.pi)) volume ∧
    (∫ θ in Icc 0 (2 * Real.pi),
      -Real.log ‖z - (ε : ℂ) * Complex.exp (θ * Complex.I)‖) / (2 * Real.pi) =
        -Real.log (max ‖z‖ ε)

/-- U2.1-CircleBounds, pp.11–12: covariance and increments have uniform
interior constants, and true circle averages admit the continuous local version.
from: U2_1_CirclePotential, X-GFF, X-Powell. -/
def U2_1_CircleBounds : Prop :=
  ∀ (z : ℂ) (r : ℝ), 0 < r →
  (∀ᵐ h ∂diskLaw z r, CirclePatch h (points (diskWindow z r))) ∧
  Measurable (fun p : Fld (diskWindow z r) × ℂ × ℝ => quantumCircle p.1 p.2.1 p.2.2) ∧
  ∀ K : Set ℂ, IsCompact K → K ⊆ Metric.ball z r →
    ∃ ε₀ > 0, ∃ C > 0, (∀ x ∈ K, Metric.closedBall x ε₀ ⊆ Metric.ball z r) ∧
    ∀ x ∈ K, ∀ y ∈ K, ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ δ ∈ Ioo (0 : ℝ) ε₀,
      |cov[fun h => quantumCircle h x ε, fun h => quantumCircle h y δ; diskLaw z r] -
        Real.log (1 / max ‖x - y‖ (max ε δ))| ≤ C ∧
      (‖x - y‖ ≤ min ε δ → 1 / 2 ≤ ε / δ → ε / δ ≤ 2 →
        ∫ h, |quantumCircle h x ε - quantumCircle h y δ| ^ 2 ∂diskLaw z r ≤
          C * (‖x - y‖ / min ε δ + |Real.log (ε / δ)|))

/-- U2.1-Ceiling, p.12: a finite random circle-average ceiling on every fixed
interior compact. The corrected cutoff probability tends to one as β→∞.
from: U2_1_CircleBounds, X-Powell, X-Lacoin, X-Gaussian. -/
def U2_1_Ceiling : Prop :=
  ∀ (z : ℂ) (r : ℝ), 0 < r → ∀ K : Set ℂ,
    IsCompact K → K ⊆ Metric.ball z r →
    ∃ ε₀ ∈ Ioo (0 : ℝ) 1,
      (∀ x ∈ K, Metric.closedBall x ε₀ ⊆ Metric.ball z r) ∧
      (∀ᵐ h ∂diskLaw z r, ∃ C : ℝ, ∀ x ∈ K, ∀ ε ∈ Ioo (0 : ℝ) ε₀,
        quantumCircle h x ε - 2 * Real.log (1 / ε) ≤ C) ∧
      Tendsto (fun β : ℝ => diskLaw z r {h | ∀ x ∈ K, ∀ ε ∈ Ioo (0 : ℝ) ε₀,
        quantumCircle h x ε - 2 * Real.log (1 / ε) ≤ β}) atTop (𝓝 1)

/-- U2.1-CircleRatio, pp.12–13: Powell's positive truncated rooted ratio,
with the terminal deficit >1 and the variance normalization retained.
from: U2_1_CircleBounds, U2_1_Ceiling, X-Powell, X-HRV. -/
def U2_1_CircleRatio : Prop :=
  ∀ (z : ℂ) (r : ℝ), 0 < r → ∀ (O : Set ℂ), IsOpen O → O.Nonempty →
    IsCompact (closure O) → closure O ⊆ Metric.ball z r →
    ∀ ε₀ ∈ Ioo (0 : ℝ) 1, (∀ x ∈ closure O, Metric.closedBall x ε₀ ⊆ Metric.ball z r) →
    ∀ β > 0,
      UniformFirstMomentTails (diskLaw z r)
        (fun ε : Ioc (0 : ℝ) ε₀ => cutoffDerivative (diskLaw z r) O β ε₀ ε) ∧
      (∀ ε ∈ Ioc (0 : ℝ) ε₀,
        IsProbabilityMeasure (rootedCutoffLaw (diskLaw z r) O β ε₀ ε) ∧
        0 < ∫ h, cutoffDerivative (diskLaw z r) O β ε₀ ε h ∂diskLaw z r) ∧
      ∀ η > 0, Tendsto (fun ε : ℝ => rootedCutoffLaw (diskLaw z r) O β ε₀ ε
        {h | η < |Real.sqrt (Real.log (1 / ε)) *
          cutoffAdditive (diskLaw z r) O β ε₀ ε h /
          cutoffDerivative (diskLaw z r) O β ε₀ ε h - Real.sqrt (2 / Real.pi)|})
        (𝓝[>] (0 : ℝ)) (𝓝 0)

/-- E2.1, p.11: fixed-field near-critical chaos divided by 2(2−γ) and signed
derivative circles have the same positive diffuse limit. The measurable selector
and its deterministic subsequence are validated here, not assumed in definitions.
from: U2_1_CircleRatio, U2_1_Subcritical, X-APS, X-DRSV-D, X-DRSV-SH, X-HRV. -/
def E2_1 : Prop :=
  ReferenceSubsequence chaosSubsequence ∧
  ∀ (z : ℂ) (r : ℝ), 0 < r →
    Measurable (criticalChaos (U := diskWindow z r)) ∧
    (∀ᵐ h ∂diskLaw z r, GoodChaos (diskWindow z r) (criticalChaos h)) ∧
    LocalWeakInProbability (diskLaw z r) (𝓝[<] (2 : ℝ)) (diskWindow z r)
      (fun γ h => normalizedChaos γ h) criticalChaos ∧
    DerivativeLimit (diskWindow z r) (diskLaw z r)

/-- U2.1-SHZero, pp.11–13: Seneta–Heyde factor √(2/π), and vanishing
unnormalized additive chaos. from: U2_1_CircleRatio, X-HRV, X-DRSV-SH. -/
def U2_1_SHZero : Prop :=
  ∀ (z : ℂ) (r : ℝ), 0 < r → ∀ φ : C(ℂ, ℝ), TestIn (diskWindow z r) φ →
    TendstoInMeasure (diskLaw z r)
      (fun ε h => Real.sqrt (Real.log (1 / ε)) * additivePair h ε φ)
      (𝓝[>] (0 : ℝ)) (fun h => Real.sqrt (2 / Real.pi) * ∫ w, φ w ∂criticalChaos h) ∧
    TendstoInMeasure (diskLaw z r) (fun ε h => additivePair h ε φ)
      (𝓝[>] (0 : ℝ)) (fun _ => 0)

/-- D2.1, p.13: the countable-cover definition agrees with the pointwise
neighborhood definition. It makes no implication from marginal to joint AC.
from: second countability of the plane and measurable pin changes. -/
def D2_1 : Prop :=
  ∀ (U : Window) (P : Measure (Fld U)),
    LocalAC U P ↔ ∀ x ∈ points U, ∃ (V : Window) (ρ : Test V),
      x ∈ points V ∧ PinnedAC P V ρ ∧
      Measurable (fun h : Fld U => pin ρ (restrictField V h))

end CriticalFK.S01
