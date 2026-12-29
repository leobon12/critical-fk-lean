import CriticalFK.S22DefsAddress
import CriticalFK.S21DefsAddress

noncomputable section
open MeasureTheory Filter
open scoped BigOperators ENNReal Topology Classical
namespace CriticalFK.S22

/-- U11.5d, pp.208–209. A forced jump with one propagated fractional moment
still pays exponentially for its scale span. from: E5.1, E11.1, L11.3, E11.10.
The explicit κ comparability is the paper's fixed truncation range. -/
def U11_5d : Prop :=
  ∀ θ κ : ℝ, 0 < θ → θ < 1 → 0 < κ → κ ≤ 1 →
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ r₀ : ℝ, 2 ≤ r₀ ∧
  ∀ (s : S21.Scales) (i₀ i₁ : ℕ), 2 ≤ s.R → i₁ ≤ i₀ → r₀ ≤ s.r i₀ →
    κ * Real.log (s.r i₁) ≤ Real.log (s.r i₀) →
    forcedSizeMoment θ (s.P i₀) (s.P i₁) ≤
      ENNReal.ofReal ((s.r i₀)⁻¹ * C * Real.exp (-c*s.g*(i₀-i₁ : ℕ)))

/-- E11.18, p.209. Normalized position majorant is a geometric convolution.
from: E11.1, E11.3, U11.5d. General finite neighborhoods; no independence or
random-code conditioning. The lower bound on box cardinality is essential. -/
def E11_18 : Prop :=
  ∀ (R θ C r : ℝ) (J : Finset ℕ) (U : ℕ → Finset ℤ)
    (m : ℕ → ℕ) (i : ℕ) (box : Finset ℤ),
    1 < R → 0 < θ → θ < 1 → 0 ≤ C → 0 < r → r ≤ box.card →
    (∀ j ∈ J, i < j → (U j).card ≤ C*r*R^(-(j-i : ℕ):ℝ)*m j) →
    positionAverage (positionMajorant R θ J U i) box ≤
      1 + C * ∑ j ∈ J.filter (i < ·), R^(-(1-θ)*(j-i : ℕ)) * m j

/-- U11.5e, pp.208–209. Independent position sums factor after dropping
distinctness. The logarithmic cost is uniformly o(N+V), not just for fixed V.
from: E11.18, L11.2, L11.3. The second clause is the exact analytic bound used
after summing the geometric convolution with bounded level multiplicities. -/
def U11_5e : Prop :=
  (∀ (k : ℕ) (box : Fin k → Finset ℤ) (F : Fin k → ℤ → ℝ),
    (∀ i q, 0 ≤ F i q) →
    ∑ q ∈ Fintype.piFinset box, ∏ i, F i (q i) =
      ∏ i, ∑ q ∈ box i, F i q) ∧
  (∀ (C : ℝ) (N m : ℕ → ℝ), 0 ≤ C →
    (∀ n, 0 < N n ∧ 0 ≤ m n) → Tendsto N atTop atTop →
    Tendsto (fun n => m n/N n) atTop (𝓝 0) →
    ∃ ε : ℕ → ℝ, (∀ n, 0 ≤ ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ (n : ℕ) (V : ℝ), 0 ≤ V →
        m n * Real.log (1 + C*V/m n) ≤ ε n*(N n+V))

/-- Summable transmitted bin weights, pp.208–209. Strict θ<β is essential.
from: E11.12, E11.16. This extra step isolates the bin summation used by L11.12. -/
def ShellBinSummation : Prop :=
  ∀ θ β C : ℝ, 0 < θ → θ < β → 0 ≤ C →
    Summable (fun k : ℕ => ((2:ℝ)^k)^(-β) * (1+C*((2:ℝ)^k)^θ)) ∧
    ∑' k : ℕ, ((2:ℝ)^k)^(-β) * (1+C*((2:ℝ)^k)^θ) =
      (1-(2:ℝ)^(-β))⁻¹ + C*(1-(2:ℝ)^(θ-β))⁻¹

end CriticalFK.S22
