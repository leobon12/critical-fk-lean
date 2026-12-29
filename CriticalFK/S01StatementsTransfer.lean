import CriticalFK.S01StatementsLocal

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S01

/-- U2.1-Shift, p.13: exact constant-shift identities and the general positive
measure multiplication lemma; the functions may depend on the measures.
from: U2_1_SHZero, E2_1, elementary integration and uniform approximation. -/
def U2_1_Shift : Prop :=
  (∀ (U : Window) (h : Fld U), CirclePatch h (points U) → ∀ c : ℝ,
    ∀ φ : C(ℂ, ℝ), TestIn U φ → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      additivePair (shift h c) ε φ = Real.exp (2 * c) * additivePair h ε φ ∧
      derivativePair (shift h c) ε φ = Real.exp (2 * c) *
        (derivativePair h ε φ - c * additivePair h ε φ)) ∧
  (∀ (U : Window) (γ : ℝ), γ ∈ Ioo (0 : ℝ) 2 →
    ∀ h : Fld U, dyadicVague (points U) (localArea γ h) (MoT.qArea γ h) →
      ∀ c : ℝ, MoT.qArea γ (shift h c) = ENNReal.ofReal (Real.exp (γ * c)) • MoT.qArea γ h) ∧
  (∀ (U : Window) (h : Fld U), CirclePatch h (points U) →
    ∀ F : ℂ → ℝ, ContinuousOn F (points U) →
      ∀ K : Set ℂ, IsCompact K → K ⊆ points U →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ z ∈ K,
          quantumCircle (h + regular U F) z ε = quantumCircle h z ε + Real.circleAverage F z ε) ∧
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω), IsProbabilityMeasure P →
    ∀ (U : Window) (N : ℝ → Ω → Measure ℂ) (M : Ω → Measure ℂ)
      (F : ℝ → Ω → ℂ → ℝ) (G : Ω → ℂ → ℝ),
    (∀ γ, Measurable (N γ) ∧ Measurable (fun x : Ω × ℂ => F γ x.1 x.2)) →
    Measurable M → Measurable (fun x : Ω × ℂ => G x.1 x.2) →
    (∀ γ, ∀ᵐ ω ∂P, LocalMeasure U (N γ ω) ∧ ContinuousOn (F γ ω) (points U)) →
    (∀ᵐ ω ∂P, LocalMeasure U (M ω) ∧ ContinuousOn (G ω) (points U)) →
    LocalWeakInProbability P (𝓝[<] (2 : ℝ)) U N M →
    (∀ K : Set ℂ, IsCompact K → K ⊆ points U → ∀ η > 0,
      Tendsto (fun γ => P {ω | ∃ z ∈ K, η < |F γ ω z - G ω z|})
        (𝓝[<] (2 : ℝ)) (𝓝 0)) →
    LocalWeakInProbability P (𝓝[<] (2 : ℝ)) U
      (fun γ ω => (N γ ω).withDensity (fun z => ENNReal.ofReal (Real.exp (γ * F γ ω z))))
      (fun ω => (M ω).withDensity (fun z => ENNReal.ofReal (Real.exp (2 * G ω z))))

/-- L2.2, p.13: all three critical limits transfer from pinned local AC;
the field functional is Borel and fixed conformal maps and deterministic smooth
additions preserve the local class. No arbitrary dependent smooth-addition AC is claimed.
from: D2_1, E2_1, U2_1_Subcritical, U2_1_Shift, U2_1_SHZero, X-GFF, X-CM. -/
def L2_2 : Prop :=
  ∀ (U : Window) (P : Measure (Fld U)), IsProbabilityMeasure P → LocalAC U P →
    CriticalLimits U P ∧
    (∀ V : Window, V ≤ U → Measurable (restrictField V : Fld U → Fld V) ∧
      ∀ᵐ h ∂P, criticalChaos (restrictField V h) = (criticalChaos h).restrict (points V)) ∧
    (∀ F : ℂ → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) F (points U) →
      LocalAC U (P.map (fun h => h + regular U F))) ∧
    ∀ (V : Window) (f : ℂ → ℂ), MoT.ConfOnto f V U →
      Measurable (MoT.chg 2 V f : Fld U → Fld V) ∧ LocalAC V (P.map (MoT.chg 2 V f))

/-- E2.2, p.13: charge-two critical area covariance, new coordinates → old.
The equality is an equality of measures, hence simultaneous for all Borel sets;
the conformal map is fixed before the almost-sure quantifier.
from: L2_2, U2_1_Subcritical, E2_1. -/
def E2_2 : Prop :=
  ∀ (U V : Window) (P : Measure (Fld U)), IsProbabilityMeasure P → LocalAC U P →
    ∀ f : ℂ → ℂ, MoT.ConfOnto f V U →
      ∀ᵐ h ∂P, (criticalChaos (MoT.chg 2 V f h)).map f = criticalChaos h

end CriticalFK.S01
