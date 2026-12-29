import CriticalFK.S14DefsKernels
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Probability.ProductMeasure

noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.S14

/-- C7.25a, p.135. In one fixed prototype, truncate the atom count and reciprocal
smallest positive weight once, before choosing a label or its failure test.
The catalogue is raw finite-mixture data, not an assumed theorem about FK inputs.
from: T7_24 (supplies this catalogue in the application). -/
def C7_25a : Prop :=
  ∀ (L Y : Type) [MeasurableSpace L] [MeasurableSpace Y]
    (μ : Measure L) [IsProbabilityMeasure μ] (c : AtomCatalogue L Y),
    c.IsMeasurable → (∀ᵐ l ∂μ, c.ValidAt l) →
    Measurable c.minWeight ∧
    (∀ᵐ l ∂μ, 0 < c.minWeight l ∧ c.minWeight l ≤ 1) ∧
    ∀ η : ℝ≥0∞, 0 < η → ∃ N₀ : ℕ, ∃ δ : ℝ≥0∞,
      0 < δ ∧ δ ≤ 1 ∧ μ (c.truncationBad N₀ δ) < η

/-- C7.25b, p.136. Weighted union bound for ANY coupling of candidate draws.
The displayed raw bound contains the bad-truncation probability, so it requires
no truncation theorem as a hypothesis. Substitution of C7.25a gives η+qα/δ.
The same δ and N₀ work separately at every label a; no infinite-label union.
from: C7_25a. -/
def C7_25b : Prop :=
  ∀ (L Y A V : Type) [MeasurableSpace L] [MeasurableSpace V]
    (μ : Measure L) [IsProbabilityMeasure μ] (c : AtomCatalogue L Y)
    (Q : A → Kernel L (ℕ → V)) [∀ a, IsMarkovKernel (Q a)]
    (bad : A → L → ℕ → Set V),
    Measurable c.count → (∀ j, Measurable (fun l => c.weight l j)) →
    (∀ᵐ l ∂μ, c.ValidAt l) →
    (∀ a j, MeasurableSet {p : L × V | p.2 ∈ bad a p.1 j}) →
    ∀ (N₀ : ℕ) (δ : ℝ≥0∞), 0 < δ → δ < ⊤ →
    ∀ a,
      (∀ l, δ ≤ c.minWeight l →
        (∑ j ∈ Finset.range (c.count l), Q a l {v | v j ∈ bad a l j}) ≤
        δ⁻¹ * ∑ j ∈ Finset.range (c.count l),
          c.weight l j * Q a l {v | v j ∈ bad a l j}) ∧
      (μ ⊗ₘ Q a) {p | ∃ j < c.count p.1, p.2 j ∈ bad a p.1 j} ≤
        μ (c.truncationBad N₀ δ) + δ⁻¹ *
          ∫⁻ l, ∑ j ∈ Finset.range (c.count l),
            c.weight l j * Q a l {v | v j ∈ bad a l j} ∂μ

/-- C7.25c, pp.135–136. At finitely many separated patches and one label per
patch, sample candidate arrays with conditional product law; only the finitely many
active slots are used. Countable padding handles a random local atom count. A selected
slot is determined from the conditioning input. An already present observation
with the selected product law can be retained, by a coupling on (input,actual,array).
No unconditional independence of the local field restrictions is asserted.
from: L7_22, T7_17, L7_18, L7_20, T7_24. -/
def C7_25c : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (B : ℕ)
    (Local V : Fin B → Type) [∀ b, MeasurableSpace (Local b)]
    [∀ b, MeasurableSpace (V b)] [∀ b, StandardBorelSpace (V b)]
    [∀ b, Nonempty (V b)] (P : Measure X) [IsProbabilityMeasure P]
    (k : (b : Fin B) → ℕ → Kernel (Local b) (V b))
    [∀ b j, IsMarkovKernel (k b j)]
    (localData : (b : Fin B) → X → Local b) (T : Fin B → X → ℕ),
    (∀ b, Measurable (localData b)) → (∀ b, Measurable (T b)) →
    ∃ (Qlocal : Kernel ((b : Fin B) → Local b) ((b : Fin B) → ℕ → V b))
      (Q : Kernel X ((b : Fin B) → ℕ → V b)),
      IsMarkovKernel Qlocal ∧ IsMarkovKernel Q ∧
      (∀ l, Qlocal l = Measure.pi
        (fun b => Measure.infinitePi (fun j => k b j (l b)))) ∧
      (∀ x, Q x = Qlocal (fun b => localData b x)) ∧
      (∀ x, (Q x).map (fun v b => v b (T b x)) =
        Measure.pi (fun b => k b (T b x) (localData b x))) ∧
      ∀ actual : Measure (X × ((b : Fin B) → V b)),
        actual = P.bind (fun x =>
          (Measure.pi (fun b => k b (T b x) (localData b x))).map (fun v => (x, v))) →
        ∃ coupled : Measure ((X × ((b : Fin B) → V b)) × ((b : Fin B) → ℕ → V b)),
          IsProbabilityMeasure coupled ∧ coupled.map Prod.fst = actual ∧
          coupled.map (fun p => (p.1.1, p.2)) = P ⊗ₘ Q ∧
          ∀ᵐ p ∂coupled, ∀ b, p.2 b (T b p.1.1) = p.1.2 b

/-- C7.25 quantitative content, pp.135–136. For one prototype and the entire
vector catalogue, choose q₀ BEFORE the label and candidate-test coupling. Every
fixed-label test with marginal failure at most q₀ then succeeds for every active
candidate except on probability ε. Local-array coupling is the separate C7.25c
clause of the printed corollary.
from: T7_24, C7_25a, C7_25b, C7_25c. -/
def CandidateUniformBound : Prop :=
  ∀ (L Y : Type) [MeasurableSpace L] [MeasurableSpace Y]
    (μ : Measure L) [IsProbabilityMeasure μ] (c : AtomCatalogue L Y),
    c.IsMeasurable → (∀ᵐ l ∂μ, c.ValidAt l) →
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ q₀ : ℝ≥0∞, 0 < q₀ ∧
    ∀ (V : Type) [MeasurableSpace V]
      (Q : Kernel L (ℕ → V)) [IsMarkovKernel Q] (bad : L → ℕ → Set V),
      (∀ j, MeasurableSet {p : L × V | p.2 ∈ bad p.1 j}) →
      (∫⁻ l, ∑ j ∈ Finset.range (c.count l),
        c.weight l j * Q l {v | v j ∈ bad l j} ∂μ) ≤ q₀ →
      (μ ⊗ₘ Q) {p | ∃ j < c.count p.1, p.2 j ∈ bad p.1 j} ≤ ε

/-- Absolute continuity transport, p.136: the density cutoff belongs to the
ONE transported law, uniformly in measurable tests, not to all field changes.
from: C7_25a, C7_25b; Radon–Nikodym density truncation. -/
def CandidateDensityTransport : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q], Q ≪ P →
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ M : ℝ≥0∞, M < ⊤ ∧
      ∀ E : Set X, MeasurableSet E → Q E ≤ ε + M * P E

/-- C7.25, pp.135–136. Quantitative fixed-label testing, coupling including
the selected observations, and the single-law density transport.
from: T7_24, C7_25a, C7_25b, C7_25c. -/
def C7_25 : Prop := CandidateUniformBound ∧ C7_25c ∧ CandidateDensityTransport

end CriticalFK.S14
