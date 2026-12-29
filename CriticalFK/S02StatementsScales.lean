import CriticalFK.S02DefsScales
import CriticalFK.S02StatementsAnnuli

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S02

/-- E2.7 decomposition obligation, p.23: independent Dirichlet pieces and a
common harmonic projection, with double centering. Existence is a conclusion.
from: X-GFF-Markov, X-GaussianHilbert. -/
def E2_7_decomposition : Prop :=
  (∃ ρ : Test annulusA, AnnularPin ρ) ∧
  ∀ Λ : ℝ, 20 < Λ → ∀ p : ℂ, ∀ m : ℕ, 1 ≤ m →
    ∀ ρ : Test annulusA, AnnularPin ρ →
      ∃ X, AnnularDecomposition Λ p m ρ X (harmonicProjection Λ p m ρ)

/-- E2.7, p.23: exponential tail uniform in center and number of scales, with
N in the exponent. Harmonic pieces are NOT independent across scales.
from: E2_7_decomposition, X-GaussianHilbert, double-centered covariance bound. -/
def E2_7_tail : Prop :=
  ∀ Λ : ℝ, 20 < Λ → ∀ ρ : Test annulusA, AnnularPin ρ →
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℝ, 0 ≤ N₀ ∧
      ∀ p : ℂ, ∀ m : ℕ, 1 ≤ m → ∀ N : ℝ, N₀ ≤ N →
        Measurable (harmonicEnergy Λ p m ρ) ∧
        S01.wholePlaneLaw {h | N * m < harmonicEnergy Λ p m ρ h} ≤
          ENNReal.ofReal (Real.exp (-c * N * m))

/-- E2.7, p.23: decomposition and quantitative estimate.
from: E2_7_decomposition, E2_7_tail. -/
def E2_7 : Prop := E2_7_decomposition ∧ E2_7_tail

/-- U2.13-failure, p.23: no-success bound at one center. The estimate is on
outer measure, so measurability of ambient success is not smuggled in; its proof
uses measurable sufficient local tests conditional on the harmonic projection.
from: E2_7, L2_12_repaired. -/
def U2_13_failure : Prop :=
  ∀ (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
    ∀ (U V : Window) (f : CoordinateChange U V) (K : Set ℂ),
    IsCompact K → K ⊆ (U : Set ℂ) →
    ∀ Λ δ : ℝ, 20 < Λ → 0 < δ →
      ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℝ, 0 ≤ N₀ ∧
        ∀ N : ℝ, N₀ ≤ N → ∀ q : ℝ, 0 < q → q < 1 →
          ∃ C : ℝ, 1 ≤ C ∧ ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → 1 ≤ m →
            ∀ p ∈ K,
            S01.wholePlaneLaw {h | ∀ j ∈ Finset.Icc m (2 * m),
              ¬Successful (localMetric ξ D U (restrictField U h))
                (pulledDistance (localMetric ξ D) f (restrictField U h))
                δ C p (scaleRadius Λ j)} ≤
              ENNReal.ofReal (Real.exp (-c * N * m) + q ^ ((m : ℝ) / 2))

/-- L2.13, p.23: one event covers EVERY point of K, including random points.
C depends on the fixed map, patch and error, not the point or scale.
The stronger lattice statement is retained for Borel–Cantelli users.
from: D2_11, U2_13_failure, X-BorelCantelli, L2.2. -/
def L2_13 : Prop :=
  ∀ (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (U V : Window) (f : CoordinateChange U V) (h : Ω → Fld U),
    P02.LocallyAC U P h → ∀ K : Set ℂ, IsCompact K → K ⊆ (U : Set ℂ) →
    ∀ Λ δ : ℝ, 20 < Λ → 0 < δ → ∃ C : ℝ, 1 ≤ C ∧
      (∀ᵐ ω ∂P, AllPointSuccess (localMetric ξ D U (h ω))
        (pulledDistance (localMetric ξ D) f (h ω)) K δ C) ∧
      ∀ᵐ ω ∂P, ∀ᶠ m in atTop,
        ∀ ij : ℤ × ℤ, gridCenter Λ m ij ∈ K →
          ∃ j ∈ Finset.Icc m (2 * m),
            Successful (localMetric ξ D U (h ω))
              (pulledDistance (localMetric ξ D) f (h ω)) δ C
              (gridCenter Λ m ij) (scaleRadius Λ j)

/-- U2.14-Lipschitz, p.24: deterministic arbitrary-loop chaining along ANY
minimizing segment. No Jordan/simple-loop hypothesis is added.
from: D2_11, L2_13, interval-cover and winding separation arguments. -/
def U2_14_Lipschitz : Prop :=
  ∀ (U : Window) (d e : P02.Distance U),
    P02.IsLocalLengthMetric d → P02.IsLocalLengthMetric e →
    ∀ δ C : ℝ, 0 < δ → 0 < C →
    ∀ (L : ℝ) (γ : ℝ → U), geodesic d L γ →
    AllPointSuccess d e ((fun t => (γ t : ℂ)) '' Ioo 0 L) δ C →
      (∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L,
        e (γ s, γ t) ≤ ENNReal.ofReal (2 * C * |t - s|)) ∧
      LipschitzOnWith (Real.toNNReal (2 * C))
        (fun t => (e (γ 0, γ t)).toReal) (Icc 0 L)

/-- U2.14-sharp, p.24: deterministic derivative and endpoint estimate. It
includes the fraction-of-an-interval inequality, using displaced centers.
The Lipschitz conclusion of the previous step is not an assumption here.
from: D2_11, L2_13, U2_14_Lipschitz, X-Rademacher. -/
def U2_14_sharp : Prop :=
  ∀ (U : Window) (d e : P02.Distance U),
    P02.IsLocalLengthMetric d → P02.IsLocalLengthMetric e →
    ∀ δ C : ℝ, 0 < δ → 0 < C →
    ∀ (L : ℝ) (γ : ℝ → U), geodesic d L γ →
    AllPointSuccess d e ((fun t => (γ t : ℂ)) '' Ioo 0 L) δ C →
    let F : ℝ → ℝ := fun t => (e (γ 0, γ t)).toReal
    (∀ t ∈ Ioo 0 L, DifferentiableAt ℝ F t → |deriv F t| ≤ 1 + δ) ∧
    e (γ 0, γ L) ≤ ENNReal.ofReal ((1 + δ) * L) ∧
    ∀ t ∈ Ioo 0 L, ∀ ε : ℝ, 0 < ε →
      ∃ p : ℂ, ∃ r u k s v : ℝ,
        0 < r ∧ r < ε ∧ ‖p - (γ t : ℂ)‖ < r / 2 ∧
        Successful d e δ C p r ∧
        u = lastRadialHit γ p (4 * r) 0 t ∧
        v = firstRadialHit γ p (4 * r) t L ∧
        k = firstRadialHit γ p (2 * r) u v ∧
        s = lastRadialHit γ p (2 * r) u v ∧
        0 ≤ u ∧ u < k ∧ k ≤ s ∧ s < v ∧ v ≤ L ∧ u < t ∧ t < v ∧
        t - u < ε ∧ v - t < ε ∧
        ‖(γ u : ℂ) - p‖ = 4 * r ∧ ‖(γ v : ℂ) - p‖ = 4 * r ∧
        ‖(γ k : ℂ) - p‖ = 2 * r ∧ ‖(γ s : ℂ) - p‖ = 2 * r ∧
        (∀ a ∈ Icc u k, InBand p r 2 4 (γ a)) ∧
        (∀ a ∈ Icc s v, InBand p r 2 4 (γ a)) ∧
        s - k ≤ C * (k - u) ∧ v - u ≤ (C + 2) * max (k - u) (v - s)

/-- P2.14, p.24: fixed-map charge-two covariance for the chosen L2.10 version.
The null set may depend on the map; all endpoints share it. Unlike the legacy
P02 contract, LocalMetricSystem is not passed as a theorem hypothesis.
from: L2_10, L2_13, U2_14_Lipschitz, U2_14_sharp;
alternative: SupercriticalConformalCovariance.Root.conformal_covariance_all_xi. -/
def P2_14 : Prop :=
  ∀ (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
    P02.FixedConformalCovariance (localMetric ξ D)

/-- E2.7/U2.13 coding bridge, p.23: harmonic restrictions have a measurable
continuous-function code, so their conditional tests use a genuine Borel kernel.
from: E2_7_decomposition, harmonic regularity, countable evaluation coding. -/
def HarmonicProjectionContinuousCode : Prop :=
  ∀ Λ : ℝ, 20 < Λ → ∀ p : ℂ, ∀ m : ℕ, 1 ≤ m →
    ∀ ρ : Test annulusA, AnnularPin ρ →
    ∃ Hc : PlaneField → Fin (m + 1) → C(annulusA, ℝ), Measurable Hc ∧
      ∀ᵐ h ∂S01.wholePlaneLaw, ∀ i : Fin (m + 1), ∀ z : annulusA,
        Hc h i z = harmonicProjection Λ p m ρ h i z

end CriticalFK.S02
