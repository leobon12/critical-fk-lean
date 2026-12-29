import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Independence.Conditional
import Mathlib.Data.List.Dedup
import Mathlib.MeasureTheory.Constructions.Pi

/-! S16-owned conditional samplers and the fair survey, pp. 150–153.
Zero total mass gives the zero measure. Probability and measurability are
obligations in statements, never fields smuggling those obligations into data. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace CriticalFK.S16

/-- Normalization used by a sampler, including the zero/infinite-mass cases. -/
def samplingMeasure {X : Type*} [MeasurableSpace X] (μ : Measure X) : Measure X :=
  (μ univ)⁻¹ • μ

/-- Ordered iid marks from normalized, unnormalized input area. -/
def areaMarkSampler {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (k : ℕ) : Measure (Fin k → X) :=
  Measure.pi (fun _ => samplingMeasure μ)

/-- Conditional normalized counting with multiplicities: indices are occurrences,
so two distinct indices can have identical geometric traces. -/
def countingSampler {X : Type*} [MeasurableSpace X]
    (a : List X) (w : X → ℝ≥0∞) : Measure X :=
  samplingMeasure ((a.map (fun x => w x • Measure.dirac x)).sum)

/-- Opposite-side samples retain separation by restriction followed by normalization.
No assertion of independent ends after the separation cut is made. -/
def oppositeEndSampler {X : Type*} [MeasurableSpace X]
    (muPlus muMinus : Measure X) (separated : Set (X × X)) : Measure (X × X) :=
  samplingMeasure (((samplingMeasure muPlus).prod (samplingMeasure muMinus)).restrict separated)

/-- The full joint central sampler: loop occurrence, opposite ends and length phase.
The input measure on loop occurrences may contain positive localization weights. -/
def centralSampler {L X Θ : Type*} [MeasurableSpace L] [MeasurableSpace X]
    [MeasurableSpace Θ] (loops : Measure L) (sidePlus sideMinus : L → Measure X)
    (phase : L → Measure Θ) (separated : Set (X × X)) : Measure (L × (X × X) × Θ) :=
  (samplingMeasure loops).bind fun l =>
    ((oppositeEndSampler (sidePlus l) (sideMinus l) separated).prod
      (samplingMeasure (phase l))).map (fun e => (l, e))

/-- Sampler identity with the entire true profile array retained. -/
def FieldOnlySampler {Ω F Z A : Type*} [MeasurableSpace Ω]
    [MeasurableSpace F] [MeasurableSpace Z] [MeasurableSpace A]
    [StandardBorelSpace A] [Nonempty A]
    (P : Measure Ω) [IsFiniteMeasure P] (fields : Ω → F) (profiles : Ω → Z) (aux : Ω → A)
    (q : Kernel F A) : Prop :=
  condDistrib aux (fun ω => (fields ω, profiles ω)) P
    =ᵐ[P.map (fun ω => (fields ω, profiles ω))] q.prodMkRight Z

/-- Canonical version of a field kernel. Standard-Borel targets are supplied at use. -/
def profileKernel {Ω F Z : Type*} [MeasurableSpace Ω]
    [MeasurableSpace F] [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    (P : Measure Ω) [IsFiniteMeasure P] (fields : Ω → F) (profiles : Ω → Z) : Kernel F Z :=
  condDistrib profiles fields P

/-- Round n revisits each previously entered caller and each of its first n targets.
Discovery still occurs before drawing the caller's own fresh source. -/
def fairQueries (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (n + 1)).product (Finset.range (n + 1))

/-- First occurrence order, skipping intrinsic caller identities already entered.
The owner supplies the quotient caller type, not raw target addresses. -/
def novelBirths {C : Type*} [DecidableEq C] (entered candidates : List C) : List C :=
  ((candidates.filter (fun c => c ∉ entered)).reverse.dedup).reverse

/-- Entire prefix retained in the next conditional law. -/
def sourcePrefix {A : Type*} (a : ℕ → A) (n : ℕ) : Fin n → A := fun i => a i

example {X : Type*} [MeasurableSpace X] :
    samplingMeasure (0 : Measure X) = 0 := by simp [samplingMeasure]

example {C : Type*} [DecidableEq C] (entered : List C) :
    novelBirths entered [] = [] := by simp [novelBirths]

lemma fairQueries_eventually (i j : ℕ) : ∀ᶠ n in atTop, (i, j) ∈ fairQueries n := by
  apply Filter.eventually_atTop.2
  refine ⟨max i j, ?_⟩
  intro n hn
  apply Finset.mem_product.mpr
  exact ⟨Finset.mem_range.mpr (lt_of_le_of_lt (le_trans (le_max_left _ _) hn)
      (Nat.lt_succ_self n)),
    Finset.mem_range.mpr (lt_of_le_of_lt (le_trans (le_max_right _ _) hn)
      (Nat.lt_succ_self n))⟩

end CriticalFK.S16
