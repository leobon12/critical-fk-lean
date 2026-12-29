import CriticalFK.S18DefsComparison
import Mathlib.Order.LiminfLimsup

noncomputable section
open Set Filter MeasureTheory Topology
open scoped ENNReal NNReal
namespace CriticalFK.S18

/-- E9.4, p.161. The inner reference unit is w times 2^(-ξm); height
conversion has the reciprocal factor, and raw costs are unchanged.
from: D9.1, L2.10. -/
def E9_4 : Prop :=
  (∀ (ξ : ℝ) (i : ℤ) (m : ℕ), 0 < weight ξ i ∧
    weight ξ (i + m) = weight ξ i * (2 : ℝ) ^ (-ξ * m) ∧
    weight ξ (i + m) * (2 : ℝ) ^ (ξ * m) = weight ξ i) ∧
  (∀ ξ : ℝ, 0 < ξ → Tendsto (fun m : ℕ => weight ξ m) atTop (𝓝 0)) ∧
  (∀ {Ω : Type} {O : IGBlueprint.Window} {W : ℕ → Type}
    (E : S17.PassageData Ω O W) (T : ℕ → ℝ) ω j (w : W j),
    (E.inUnits T).edges ω j w = E.edges ω j w)

/-- E9.5, p.162. Uniform compact metric cutoffs preserve a fixed positive
part of every shortcut event. General common-marginal form; the extrema run
over the WHOLE compact endpoint/rectangle family, not the selected pair.
from: L9.5, L2.10, X-DG-topology. -/
def E9_5 : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω), IsProbabilityMeasure μ →
    ∀ (lo hi : Ω → ℝ) (S : ℤ → Set Ω) (labels : Set ℤ) (p : ℝ),
      Measurable lo → Measurable hi → 0 < p →
      (∀ᵐ ω ∂μ, 0 < lo ω ∧ lo ω ≤ hi ω) →
      (∀ i ∈ labels, MeasurableSet (S i) ∧ ENNReal.ofReal p ≤ μ (S i)) →
      ∃ a b : ℝ, 0 < a ∧ a < b ∧ ∀ i ∈ labels,
        ENNReal.ofReal (p / 2) ≤ μ (S i ∩ {ω | a ≤ lo ω ∧ hi ω ≤ b})

/-- E9.6, p.163. Replace the printed much-less-than by a fixed strict
inequality with room for all twelve cap joins and four additional joins.
The chosen m works for every positive outer unit and precedes η,E,N.
from: E9.4, U9.4b. -/
def E9_6 : Prop :=
  ∀ ξ K e a : ℝ, 0 < ξ → 0 ≤ K → 0 < e → 0 < a →
    ∃ m : ℕ, 0 < m ∧ ∀ w : ℝ, 0 < w →
      let u := w * weight ξ m
      let B₀ := (K + 12 * e) * u
      0 < u ∧ 0 < B₀ ∧ B₀ + 4 * e * u < a * w / 2

/-- E9.14, p.171. Long backward runs admit one diagonal subsequence for
all fixed ratios. No uniform-in-i bound is asserted at this stage.
from: L9.3, U9.6a. -/
def E9_14 : Prop :=
  ∀ (a : ℕ → ℝ) (j : ℕ → ℕ) (ξ M : ℝ),
    (∀ n, 0 < a n) → Tendsto j atTop atTop → 1 < M →
    (∀ i : ℕ, ∀ᶠ k in atTop, ∀ l ≤ i,
      l < j k ∧ M⁻¹ ≤ a (j k - l) / a (j k - l - 1) ∧
        a (j k - l) / a (j k - l - 1) ≤ M) →
    ∃ (s : ℕ → ℕ) (r : ℕ → ℝ), StrictMono s ∧ r 0 = 1 ∧
      (∀ i, 0 < r i) ∧ ∀ i,
        Tendsto (fun k => a (j (s k) - i) / (a (j (s k)) * weight ξ i))
          atTop (𝓝 (r i))

/-- U9.6d, p.172. Block contraction and adjacent bounds give a power
bound and divergence, for an arbitrary positive sequence. m must be positive.
from: U9.6c. -/
def U9_6d : Prop :=
  ∀ (a : ℕ → ℝ) (σ M : ℝ) (m J : ℕ),
    (∀ j, 0 < a j) → 0 < σ → 1 < M → 0 < m →
    (∀ j ≥ J, a j / a (j + 1) ≤ M ∧
      a j / a (j + m) ≤ (2 : ℝ) ^ (-σ * m)) →
    (∃ K : ℝ, 0 < K ∧ ∀ j' j : ℕ, j' ≤ j →
      a j' / a j ≤ K * (2 : ℝ) ^ (-σ * ((j - j' : ℕ) : ℝ))) ∧
    Tendsto a atTop atTop

/-- E9.13, pp.171–172. The clamped dyadic extension transfers a dyadic
power bound to every 1 ≤ P' ≤ P. The low-P extension is fixed, not arbitrary.
from: U9.6c, U9.6d. -/
def E9_13 : Prop :=
  ∀ (a : ℕ → ℝ) (σ : ℝ), (∀ j, 0 < a j) → 0 < σ →
    (∃ K : ℝ, 0 < K ∧ ∀ j' j : ℕ, j' ≤ j →
      a j' / a j ≤ K * (2 : ℝ) ^ (-σ * ((j - j' : ℕ) : ℝ))) →
    (∃ K : ℝ, 0 < K ∧ ∀ P' P : ℝ, 1 ≤ P' → P' ≤ P →
      scale a P' / scale a P ≤ K * (P' / P) ^ σ) ∧
    Tendsto (scale a) atTop atTop

end CriticalFK.S18
