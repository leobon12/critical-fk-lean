import CriticalFK.S18StatementsRepairs
import CriticalFK.S18DefsOwnerAdapters

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S18

/-- E9.10 accounting. The occupation argument gives the explicit constant
c₀ = β/(4K₀). One half is the middle arclength half, the other is the eventual
retained probability p_E/2. There is no independence hypothesis.
from: finite Tonelli and the all-point shell-cover occupation estimate. -/
def E9_10_accounting : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (v : VisitInput Ω)
    (H : ℕ → Set Ω) (β K₀ : ℝ),
    IsProbabilityMeasure v.inputLaw → MeasurableSet v.event →
    (∀ N, MeasurableSet (H N) ∧ Measurable (v.inputWeight N)) →
    0 < β → 0 < K₀ → 0 < v.A → 0 < v.inputLaw v.event →
    Tendsto (fun N => v.inputLaw (H N)ᶜ) atTop (𝓝 0) →
    (∀ᶠ N : ℕ in atTop, ∀ᵐ ω ∂v.inputLaw.restrict (v.event ∩ H N),
      ENNReal.ofReal (β * N * v.A / 2) ≤ ENNReal.ofReal K₀ * v.inputWeight N ω) →
    ∀ᶠ N : ℕ in atTop,
      ENNReal.ofReal (β / (4 * K₀) * v.A * N) * v.inputLaw v.event ≤
        ∫⁻ ω, v.inputWeight N ω ∂v.inputLaw

/-- E9.11 accounting. Sum the telescoped gain over Q colors and N+1 labels.
The exact conversion is w_i/u_i = 2^(ξm), and N+1 ≤ 2N for N≥1.
from: U9.5d, E9.4, the certificate triangle inequality along the geodesic. -/
def E9_11_accounting : Prop :=
  ∀ (n Q N m : ℕ) (label : Fin n → ℤ) (color : Fin n → Fin Q)
    (ξ δ κ η A : ℝ), 1 ≤ N → 0 < δ → 0 ≤ κ → 0 < η → 0 < A →
    (∀ e, (N : ℤ) ≤ label e ∧ label e ≤ 2 * N) →
    (∀ i ∈ Finset.Icc (N : ℤ) (2 * N), ∀ c : Fin Q,
      ∑ e ∈ Finset.univ.filter (fun e => label e = i ∧ color e = c),
        δ * weight ξ (label e + m) ≤ κ * η * A) →
    (∑ e, weight ξ (label e)) ≤
      (2 * Q * κ * (weight ξ m)⁻¹ / δ) * η * A * N

/-- The owner's raw cost maps are measurable before their laws are formed.
This supplies the separate no-junk branch obligation for the pushforward
adapters; it is a statement, never a field of a probability-measure definition.
from: S17.passage_budget_measurable, D7.3, L7.4. -/
def Owner_cost_versions : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] {O : Window} {W : ℕ → Type}
    (μ : Measure Ω) (E : S17.PassageData Ω O W)
    (g : S15.ShellGeometry) (s : S15.Shell),
    IsProbabilityMeasure μ → S17.MeasurableReader E → ∀ j,
      Measurable (fun ω => S17.windingCost E ω j g s) ∧
      Measurable (fun ω => S17.traversalCost E ω j g s) ∧
      IsProbabilityMeasure (windingLaws μ E g s j) ∧
      IsProbabilityMeasure (traversalLaws μ E g s j)

end CriticalFK.S18
