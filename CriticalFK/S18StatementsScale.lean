import CriticalFK.S18DefsOwnerAdapters
import CriticalFK.S18StatementsVisits

noncomputable section
open Set Filter MeasureTheory Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S18

/-- E9.12, p.170. One positive pair of constants works for every extraction
and every integer offset, including forward offsets. Liminf and limsup use
the same denominator T_k w_r and the actual winding quantile sequence.
from: P9.7, E9.1, D9.1, L7.21, X-DG-topology. -/
def E9_12 {E Ω : Type} [MeasurableSpace Ω] {O : Window} {W : ℕ → Type}
    (q : QuantileInput E Ω O W) : Prop :=
  ∃ d₀ D₀ : ℝ, 0 < d₀ ∧ d₀ < D₀ ∧ ∀ e : E,
    let x := q.comparison e
    (x.passage 0).DivergingUnits → 0 < x.C 0 → x.C 0 < ∞ →
    ∀ r : ℤ,
      d₀ * (x.C 0).toReal ≤ liminf (q.ratio e r) atTop ∧
      liminf (q.ratio e r) atTop ≤ limsup (q.ratio e r) atTop ∧
      limsup (q.ratio e r) atTop ≤ D₀ * (x.C 0).toReal ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
        d₀ * (x.C 0).toReal - ε ≤ q.ratio e r k ∧
        q.ratio e r k ≤ D₀ * (x.C 0).toReal + ε)

/-- U9.6a, p.170. Quantile normalization forces positivity as well as a
universal bounded factor, and the narrower traversal test strictly re-passes
at every fixed forward/backward offset, with probability and budget slack.
from: E9.12, E9.1, D9.1. -/
def U9_6a {E Ω : Type} [MeasurableSpace Ω] {O : Window} {W : ℕ → Type}
    (q : QuantileInput E Ω O W) : Prop :=
  ∃ (d₀ D₀ d₁ : ℝ), 0 < d₀ ∧ d₀ < D₀ ∧ 0 < d₁ ∧ ∀ e : E,
    let x := q.comparison e
    (x.passage 0).DivergingUnits → x.C 0 < ∞ →
    ((x.passage 0).denominator = fun k => q.a (q.index e k)) →
    ENNReal.ofReal (1 / D₀) ≤ x.C 0 ∧ x.C 0 ≤ ENNReal.ofReal (1 / d₀) ∧
      ∀ r : ℤ, StrictTraversalRetest
        (fun k => q.traversal (((q.index e k : ℤ) - r).toNat))
        (fun k => q.a (((q.index e k : ℤ) - r).toNat)) q.εL d₁

/-- L9.8, p.170. Both uniform quantile comparison and normalized strict
traversal retesting, without an atomlessness assumption on the cost law.
from: P9.7, D9.1, E9.1, E9.12, U9.6a, L7.21. -/
def L9_8 {E Ω : Type} [MeasurableSpace Ω] {O : Window} {W : ℕ → Type}
    (q : QuantileInput E Ω O W) : Prop := E9_12 q ∧ U9_6a q

/-- U9.6b, p.171. More than four fifths of the translated interval is good,
with one constant for all backward limits and offsets. The threshold N_i may
depend on i; the translated-overlap conclusion includes every pair i,j.
from: E9.14, L9.2, E9.1, D9.1. -/
def U9_6b (a : ℕ → ℝ) (ξ : ℝ) (passes : ℕ → Prop) : Prop :=
  ∃ L₀ : ℝ, 1 < L₀ ∧ ∀ r ∈ BackwardLimits a ξ passes,
    (∀ i, 0 < r i) ∧ r 0 = 1 ∧
    (∀ i : ℕ, ∀ᶠ N : ℕ in atTop,
      (4 : ℝ) * N / 5 - 2 ≤
        ((Finset.Icc N (2 * N)).filter
          (fun l => r i / L₀ < r (i + l) ∧ r (i + l) < L₀ * r i)).card) ∧
    ∀ i j : ℕ, (L₀ ^ 2)⁻¹ ≤ r i / r j ∧ r i / r j ≤ L₀ ^ 2

/-- U9.6c, pp.171–172. Every sufficiently late index passes all three
tests. Constants precede the eventual index; the block length is positive.
from: L9.3, U9.6b, P9.7, L9.8. -/
def U9_6c {E Ω : Type} [MeasurableSpace Ω] {O : Window} {W : ℕ → Type}
    (q : QuantileInput E Ω O W) : Prop :=
  ∃ M d slack : ℝ, 1 < M ∧ 0 < d ∧ 0 < slack ∧ slack < q.εL ∧
    ∀ σ : ℝ, 0 < σ → σ < q.ξ →
      ∃ m J : ℕ, 0 < m ∧ ∀ j ≥ J, ScaleTest q.a q.traversal q.εL σ M d slack m j

/-- Exact model-facing form of E9.13. The general dyadic conversion lemma
is S18.E9_13; here the original quantile sequence supplies its input.
from: U9.6c, U9.6d, E9.13. -/
def E9_13_model {E Ω : Type} [MeasurableSpace Ω] {O : Window} {W : ℕ → Type}
    (q : QuantileInput E Ω O W) : Prop :=
  PowerGrowth q.a q.ξ ∧ Tendsto (scale q.a) atTop atTop

/-- U9.6e, p.172. For arbitrary diverging units, the dyadic ratio can
converge to 2. `extractions` is the owner's set of paired arbitrary-area and
area-one joint extractions of the SAME subsequence, with restored marks/chart.
It is an input object, not redefined here. Both comparisons retain all offsets.
from: P9.7, L9.8, L7.21, P7.19, L7.27, L8.8, E7.2. -/
def U9_6e {E Ω : Type} [MeasurableSpace Ω] {O : Window} {W : ℕ → Type}
    (q : QuantileInput E Ω O W)
    (extractions : (ℕ → ℝ) → (ℕ → ℕ) →
      Set (ComparisonInput Ω O W × ComparisonInput Ω O W))
    (state : Ω → ST2.State) (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric) : Prop :=
  ∃ lo hi : ℝ≥0, 0 < lo ∧ lo ≤ hi ∧
    ∀ P : ℕ → ℝ, Tendsto P atTop atTop →
    ∃ (s : ℕ → ℕ) (ratio : ℝ) (x y : ComparisonInput Ω O W) (a : ℝ≥0),
      StrictMono s ∧ 1 ≤ ratio ∧ ratio ≤ 2 ∧
      Tendsto (fun k => P (s k) / (2 : ℝ) ^ dyadicIndex (P (s k))) atTop (𝓝 ratio) ∧
      (x, y) ∈ extractions P s ∧
      (x.passage 0).denominator = (fun k => scale q.a (P (s k))) ∧
      (y.passage 0).denominator = (fun k => scale q.a (P (s k))) ∧
      lo ≤ a ∧ a ≤ hi ∧ x.Rigid a ∧ y.Rigid a ∧ SphereIdentification y state ξ D

/-- P9.9, pp.171–172. All subcritical power bounds and universal positive
local comparison factors along further extractions, including area one.
from: L9.3, L9.8, P9.7, L9.2, E9.14, U9.6b, U9.6c, E9.13, U9.6e. -/
def P9_9 {E Ω : Type} [MeasurableSpace Ω] {O : Window} {W : ℕ → Type}
    (q : QuantileInput E Ω O W)
    (extractions : (ℕ → ℝ) → (ℕ → ℕ) →
      Set (ComparisonInput Ω O W × ComparisonInput Ω O W))
    (state : Ω → ST2.State) (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric) : Prop :=
  E9_13_model q ∧ U9_6e q extractions state ξ D

/-- R9.10, p.172. The exact scope of local comparison: every protected
bounded-cost path has the intrinsic lower bound, while upper endpoints are
chosen in open ports. No attachment estimate for specified vertices is made.
from: D9.1, P9.9. -/
def R9_10 {Ω : Type} [MeasurableSpace Ω] {O : Window} {W : ℕ → Type}
    (x : ComparisonInput Ω O W) : Prop :=
  (x.passage 0).DivergingUnits → 0 < x.C 0 → x.C 0 < ∞ →
    let a := (x.C 0).toNNReal
    ∀ i : ℤ, ∀ μ ∈ x.laws i, ∀ᵐ ω ∂μ,
    S17.UpperAt (x.passage i) (x.metric i ω) a ω ∧
    ∀ (r : ℕ → ℕ) (w : (n : ℕ) → W (r n)) (K V : Set O) (p q : O),
      S17.Protected (x.passage i) ω r w K p q → IsOpen V → K ⊆ V →
      ∀ B₀ : ℝ≥0, (∀ᶠ n in atTop, (x.passage i).cost ω (r n) (w n) ≤ B₀) →
        (a : ℝ≥0∞) * P02.internalDistance (x.metric i ω) V p q ≤
          liminf (fun n => (x.passage i).cost ω (r n) (w n)) atTop

/-- Explicit finite translated-majority lemma used inside U9.6b. Its
strict probability contradictions are distinct obligations in the model node.
from: finite interval counting. -/
def U9_6b_counting : Prop :=
  ∀ (r : ℕ → ℝ) (L : ℝ), 1 < L → (∀ i, 0 < r i) →
    (∀ i : ℕ, ∀ᶠ N : ℕ in atTop,
      (4 : ℝ) * N / 5 - 2 ≤
        ((Finset.Icc N (2 * N)).filter
          (fun l => r i / L < r (i + l) ∧ r (i + l) < L * r i)).card) →
    ∀ i j : ℕ, (L ^ 2)⁻¹ ≤ r i / r j ∧ r i / r j ≤ L ^ 2

end CriticalFK.S18
