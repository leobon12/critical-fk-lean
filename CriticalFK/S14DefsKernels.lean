import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-! S14, pp. 134–136. Values of kernels, not a space of kernel functions.
All sigma algebras below are the evaluation sigma algebra and its countable
products. No finite-support or measurability assertion is built into the data. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace CriticalFK.S14

/-- A coordinate is a probability measure on the specified profile space. -/
abbrev KernelVector (A : Type*) (V : A → Type*) [∀ a, MeasurableSpace (V a)] :=
  (a : A) → ProbabilityMeasure (V a)

/-- Explicit point-mass default for totalized conditional-vector constructors. -/
def defaultKernelVector {A : Type*} {V : A → Type*}
    [∀ a, MeasurableSpace (V a)] [∀ a, Nonempty (V a)] : KernelVector A V :=
  fun a => ⟨Measure.dirac (Classical.choice (inferInstance : Nonempty (V a))),
    inferInstance⟩

instance kernelVector_nonempty {A : Type*} {V : A → Type*}
    [∀ a, MeasurableSpace (V a)] [∀ a, Nonempty (V a)] :
    Nonempty (KernelVector A V) := ⟨defaultKernelVector⟩

/-- Evaluate already chosen Markov versions at one full input. -/
def kernelVector {X A : Type*} {V : A → Type*} [MeasurableSpace X]
    [∀ a, MeasurableSpace (V a)] (k : (a : A) → Kernel X (V a))
    [∀ a, IsMarkovKernel (k a)] (x : X) : KernelVector A V :=
  fun a => ⟨k a x, inferInstance⟩

/-- For probability laws, finite support is concentration on a finite set.
Every use supplies a probability law; there is no topological support here. -/
def FiniteSupport {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) : Prop :=
  ∃ s : Set Y, s.Finite ∧ ν s = 1

/-- A single finite tag for the joint vector; inactive entries carry zero weight.
Measurability, positivity, distinctness and representation are separate assertions. -/
structure AtomCatalogue (L Y : Type*) where
  count : L → ℕ
  value : L → ℕ → Y
  weight : L → ℕ → ℝ≥0∞

def AtomCatalogue.law {L Y : Type*} [MeasurableSpace Y]
    (c : AtomCatalogue L Y) (l : L) : Measure Y :=
  ∑ j ∈ Finset.range (c.count l), c.weight l j • Measure.dirac (c.value l j)

def AtomCatalogue.ValidAt {L Y : Type*} (c : AtomCatalogue L Y) (l : L) : Prop :=
  0 < c.count l ∧
  (∀ j < c.count l, 0 < c.weight l j) ∧
  (∀ j, c.count l ≤ j → c.weight l j = 0) ∧
  (∑ j ∈ Finset.range (c.count l), c.weight l j) = 1 ∧
  Set.InjOn (c.value l) (Set.Iio (c.count l))

def AtomCatalogue.IsMeasurable {L Y : Type*} [MeasurableSpace L]
    [MeasurableSpace Y] (c : AtomCatalogue L Y) : Prop :=
  Measurable c.count ∧ (∀ j, Measurable (fun l => c.value l j)) ∧
    ∀ j, Measurable (fun l => c.weight l j)

/-- Minimum over active atoms only; the empty-catalogue value is one. -/
def AtomCatalogue.minWeight {L Y : Type*} (c : AtomCatalogue L Y) (l : L) : ℝ≥0∞ :=
  if c.count l = 0 then 1 else (Finset.range (c.count l)).inf (c.weight l)

/-- The first matching active index, with zero as an explicit null-set default. -/
def AtomCatalogue.tag {L Y : Type*} (c : AtomCatalogue L Y) (l : L) (y : Y) : ℕ :=
  if h : ∃ j, j < c.count l ∧ c.value l j = y then Nat.find h else 0

def AtomCatalogue.truncationBad {L Y : Type*} (c : AtomCatalogue L Y)
    (n : ℕ) (δ : ℝ≥0∞) : Set L :=
  {l | n < c.count l ∨ c.minWeight l < δ}

/-- A genuine one-atom instance, also used as the total default catalogue. -/
def singletonCatalogue {L Y : Type*} (f : L → Y) : AtomCatalogue L Y where
  count := fun _ => 1
  value := fun l _ => f l
  weight := fun _ j => if j = 0 then 1 else 0

theorem singletonCatalogue_law {L Y : Type*} [MeasurableSpace Y]
    (f : L → Y) (l : L) : (singletonCatalogue f).law l = Measure.dirac (f l) := by
  simp [AtomCatalogue.law, singletonCatalogue]

theorem singletonCatalogue_valid {L Y : Type*} (f : L → Y) (l : L) :
    (singletonCatalogue f).ValidAt l := by
  simp only [AtomCatalogue.ValidAt, singletonCatalogue]
  refine ⟨by decide, ?_, ?_, by simp, ?_⟩
  · intro j hj
    have : j = 0 := by omega
    simp [this]
  · intro j hj
    simp [show j ≠ 0 by omega]
  · intro i hi j hj _
    simp only [mem_Iio] at hi hj
    omega

theorem kernelVector_coordinate {X A : Type*} {V : A → Type*}
    [MeasurableSpace X] [∀ a, MeasurableSpace (V a)]
    (k : (a : A) → Kernel X (V a)) [∀ a, IsMarkovKernel (k a)] (x : X) (a : A) :
    ((kernelVector k x a : ProbabilityMeasure (V a)) : Measure (V a)) = k a x := rfl

end CriticalFK.S14
