import CriticalFK.S02DefsSelectors
import CriticalFK.S02StatementsFinal
import CriticalFK.S02StatementsSignedRepaired

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S02

/-- L2.10/R2.17 selection repair, pp.20,26: Borel essential-value selection
for ANY Polish output. This supplies the omitted 'take the common value' step.
from: measurable Dirac embedding and its Borel inverse. -/
def EssentialValueMeasurable : Prop :=
  ∀ {E : Type} [MetricSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    (e : E),
    letI : MeasurableSpace (ProbabilityMeasure E) := borel (ProbabilityMeasure E)
    MeasurableSet {ν : ProbabilityMeasure E | ∃ x : E, (ν : Measure E) = Measure.dirac x} ∧
    Measurable (essentialValue e)

/-- U2.12-Lusin application bridge, pp.22–23: an explicit common Polish code
is H⁻¹ of the sphere, read as a local distribution on B. Coupled lifts have
uniformly AC laws and converge in its NORM metric. The positive reference law
and the measurable lifts are conclusions. This exposes rather than assumes the
Sobolev/cylinder-sigma bridge omitted in the text.
from: E2_6, U2_12_UAC, cutoff Markov decomposition and Sobolev pullback continuity. -/
def U2_12_SobolevBridge : Prop :=
  Measurable (fun H : ST2.HMinusOne => restrictField annulusB (ST2.scalarPlane H)) ∧
  ∀ (U V : Window) (f : CoordinateChange U V) (K : Set ℂ),
    IsCompact K → K ⊆ (U : Set ℂ) → ∀ M : ℝ, 0 ≤ M →
    ∃ μ : Measure ST2.HMinusOne, IsProbabilityMeasure μ ∧
    ∃ X Y : ℂ → ℝ → (ℂ → ℝ) → Fld annulusA → ST2.HMinusOne,
    ∃ r₀ : ℝ, 0 < r₀ ∧
      (∀ p ∈ K, ∀ r ∈ Ioo 0 r₀, ∀ u : ℂ → ℝ,
        ContDiffOn ℝ (⊤ : ℕ∞) u (annulusA : Set ℂ) →
        SmoothBoundModConstants (annulusPlus : Set ℂ) M u →
          Measurable (X p r u) ∧ Measurable (Y p r u) ∧
          ∀ᵐ h ∂gffLaw annulusA (fun _ => 0),
            restrictField annulusB (ST2.scalarPlane (X p r u h)) =
              oldAnnulusInput h (centeredAddition M u) ∧
            restrictField annulusB (ST2.scalarPlane (Y p r u h)) =
              newAnnulusInput h (centeredAddition M u) f.forward f.inverse p r) ∧
      (∀ η : ℝ, 0 < η → ∃ τ : ℝ, 0 < τ ∧
        ∀ E : Set ST2.HMinusOne, MeasurableSet E → μ E ≤ ENNReal.ofReal τ →
        ∀ p ∈ K, ∀ r ∈ Ioo 0 r₀, ∀ u : ℂ → ℝ,
          ContDiffOn ℝ (⊤ : ℕ∞) u (annulusA : Set ℂ) →
          SmoothBoundModConstants (annulusPlus : Set ℂ) M u →
            gffLaw annulusA (fun _ => 0) {h | X p r u h ∈ E} ≤ ENNReal.ofReal η ∧
            gffLaw annulusA (fun _ => 0) {h | Y p r u h ∈ E} ≤ ENNReal.ofReal η) ∧
      ∀ a η : ℝ, 0 < a → 0 < η → ∃ r₁ : ℝ, 0 < r₁ ∧ r₁ ≤ r₀ ∧
        ∀ p ∈ K, ∀ r ∈ Ioo 0 r₁, ∀ u : ℂ → ℝ,
          ContDiffOn ℝ (⊤ : ℕ∞) u (annulusA : Set ℂ) →
          SmoothBoundModConstants (annulusPlus : Set ℂ) M u →
            gffLaw annulusA (fun _ => 0)
              {h | a < dist (X p r u h) (Y p r u h)} ≤ ENNReal.ofReal η

/-- P2.16 normalization bridge, p.25: the chosen planar local version agrees
with ST2's fixed dgLocal on every buffered chart of the actual critical sphere.
from: L2_10, L2.8, P2.9, constant-homogeneous local transfer. -/
def SphereLocalMetricBridge : Prop :=
  ∀ (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
    ∀ U : Window, ST2.ChartAway (Homeomorph.refl ST2.Sphere) U →
      ∀ᵐ s ∂(ST2.Pcrit : Measure ST2.State), ∀ x y : U,
        localMetric ξ D U (restrictField U (ST2.localField 2 s.1)) (x, y) =
          ST2.dgLocal D U (restrictField U (ST2.localField 2 s.1)) (x, y)

/-- L2.18 normalization bridge, pp.26–27: local S01 and sphere ST2 circle
versions, and their positive limits, agree on buffered patches. Different total
circle-average definitions are not silently identified definitionally.
from: E2.1, L2.2, P2.9, uniqueness of circle-average modifications. -/
def SphereSignedBridge : Prop :=
  ∀ U : Window, ST2.ChartAway (Homeomorph.refl ST2.Sphere) U →
    (∀ᵐ s ∂(ST2.Pcrit : Measure ST2.State),
      (S01.criticalChaos (restrictField U (ST2.localField 2 s.1))).map pt =
        (ST2.criticalArea s.1).restrict (pt '' (U : Set ℂ))) ∧
    ∀ K : Set ℂ, IsCompact K → K ⊆ (U : Set ℂ) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ s ∂(ST2.Pcrit : Measure ST2.State), ∀ z ∈ K,
        signedDensity (restrictField U (ST2.localField 2 s.1)) ε z =
          ST2.derivativeDensity (ST2.localField 2 s.1) ε z

end CriticalFK.S02
