import CriticalFK.P25Contain
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.ProductMeasure

/-! Two self-contained lemmas of the short route for Section 6. Closed propositions; not steps of the list. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex MeasureTheory TopologicalSpace
open scoped ENNReal
open QuantumZipper (H)
open LQGMetric (DistOn TestOn IsZeroBoundaryGFF)
open InteractingSLE InteractingSLE.GFF InteractingSLE.Sec6 InteractingSLE.LocalSets
namespace CriticalFK.X6
open P25

/-- **Localized extremal containment**. `A` has bounded means through the set (`kA`: this is what
excludes first-passage sets), `B` is any local set (it may be fat), `C = A ∪ B`. On an event `G` of the record of `B` on which `z` is off `B`, and on
which the mean of `A` lies on one side of the mean of `B` everywhere in the `B`-cell of `z` off `A`: `A` does not enter the `B`-cell of `z`.
Proof: `P25.mean_le` (comparison with the harmonic function `vB` in the `C`-cell of `z` instead of a constant), `P25.extreme` localized to
`G ∩ {Fr ρ (B ω) z} ∩ {|vB ω z| ≤ M}` (then `C` comes near `z` only through `A`, so `P25.small_prob` is needed for `A` only), `P25.cell_eq`. -/
def Extremal : Prop :=
  ∀ (Ω : Type) (𝒢 𝒢' 𝒥 : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → DistOn upperHalfPlaneOpens) (A B : Ω → Set ℂ) (gA gB gC : Ω → DistOn upperHalfPlaneOpens) (vA vB vC : Ω → ℂ → ℝ),
    IsZeroBoundaryGFF upperHalfPlaneOpens h P →
    LSet 𝒢 P h A gA vA → LSet 𝒢' P h B gB vB → LSet 𝒥 P h (fun ω => A ω ∪ B ω) gC vC → 𝒢 ≤ 𝒥 → 𝒢' ≤ 𝒥 →
    ∀ K : ℝ, 0 < K → (∀ δ (hδ : 0 < δ) y, ∀ᵐ ω ∂P, |pt δ hδ (gA ω) y| ≤ K) →
    ∀ z : ℂ, 0 < z.im → (∀ᵐ ω ∂P, z ∉ A ω) →
    ∀ G : Set Ω, MeasurableSet[𝒢'] G → (∀ᵐ ω ∂P, ω ∈ G → z ∉ B ω) →
    ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
    (∀ᵐ ω ∂P, ω ∈ G → ∀ y ∈ connectedComponentIn (H \ B ω) z, y ∉ A ω → σ * vA ω y ≤ σ * vB ω y) →
    ∀ᵐ ω ∂P, ω ∈ G → connectedComponentIn (H \ (A ω ∪ B ω)) z = connectedComponentIn (H \ B ω) z

/-- Fair independent steps `±1`: the law of the sequence of increments is the product of fair coins. -/
def FairSteps {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (q : ℕ → Ω → ℤ) : Prop :=
  (∀ j, Measurable (q j)) ∧ (∀ᵐ ω ∂P, ∀ j, q (j + 1) ω = q j ω + 1 ∨ q (j + 1) ω = q j ω - 1) ∧
    ∀ (n : ℕ) (s : Fin n → Bool),
      P {ω | ∀ i : Fin n, q (i + 1) ω = q i ω + (if s i then 1 else -1)} = (1 / 2 : ℝ≥0∞) ^ n

/-- **Uniform coalescence of two nested chains**. Two strictly decreasing chains of cells `Q k`, `W j`
around one point with labels (unit `2λ`) which take fair steps, each for its own chain; nothing is assumed about their joint law. `hWQ`, `hQW` is (STAR): a cell
of one chain which lies in a cell of the other chain with a DIFFERENT label lies in the next cell of that chain. The bound `m` depends only on `M` and `ε`:
if each chain has entered the first cell of the other after at most `M` steps, then with probability at least `1 - ε` they have a common cell among the first `m`.
Proof: `k(j) = max {k | W j ⊆ Q k}` satisfies `-M ≤ k(j) - j ≤ M` and `k(j) - j` is monotone (STAR, and labels of neighbours differ), the same for
`l(k) = max {j | Q k ⊆ W j}`; so there are at most `4 M` jumps; on a stretch without a jump `W j ⊆ Q (j + D) ⊆ W (j + D + D')`, so `D + D' ≤ 0`; equality gives
a common cell; else `w j = w (j - p)` on the stretch, `1 ≤ p ≤ 2 M` (STAR at the maximum), which for a stretch of length `L` at a fixed place has probability at most
`2 ^ (p - L)`; union over places and `p`. -/
def Coalesce : Prop :=
  ∀ (M : ℕ) (ε : ℝ), 0 < ε → ∃ m : ℕ, ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) [IsProbabilityMeasure P]
    (Q W : ℕ → Ω → Set ℂ) (q w : ℕ → Ω → ℤ), FairSteps P q → FairSteps P w →
    (∀ᵐ ω ∂P, ∀ k, Q (k + 1) ω ⊂ Q k ω) → (∀ᵐ ω ∂P, ∀ j, W (j + 1) ω ⊂ W j ω) →
    (∀ᵐ ω ∂P, ∀ j k, W j ω ⊆ Q k ω → w j ω ≠ q k ω → W j ω ⊆ Q (k + 1) ω) →
    (∀ᵐ ω ∂P, ∀ j k, Q k ω ⊆ W j ω → q k ω ≠ w j ω → Q k ω ⊆ W (j + 1) ω) →
    ∃ N : Set Ω, MeasurableSet N ∧ P N ≤ ENNReal.ofReal ε ∧
      ∀ᵐ ω ∂P, (∃ j ≤ M, W j ω ⊆ Q 0 ω) → (∃ k ≤ M, Q k ω ⊆ W 0 ω) → ω ∉ N → ∃ j ≤ m, ∃ k ≤ m, W j ω = Q k ω

end CriticalFK.X6
