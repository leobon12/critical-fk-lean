import CriticalFK.S16DefsSamplers
import CriticalFK.S09DefsComparison

/-! Explicit fair, duplicate-free survey. Children are the owner's complete
birth identities detected by finite target/cutoff tests, not a new caller type. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.S16

/-- Round n applies the first n tests again to every already entered caller. -/
def survey {C : Type*} [DecidableEq C] (roots : List C)
    (children : C → ℕ → List C) : ℕ → List C
  | 0 => roots.reverse.dedup.reverse
  | n+1 => let old := survey roots children n
           old ++ novelBirths old
             (old.flatMap (fun c => (List.range (n+1)).flatMap (children c)))

def Discoverable {C : Type*} (roots : List C) (children : C → ℕ → List C) (c : C) : Prop :=
  ∃ root ∈ roots, Relation.ReflTransGen (fun a b => ∃ k, b ∈ children a k) root c

/-- Stable joint sampler convergence, against outputs including the true profiles.
This is the general fallback interface for an absent owner-specific conditional
sampler convergence adapter. It is stronger than marginal weak convergence. -/
def StableSampler {F Z A : Type*} [MeasurableSpace F] [MeasurableSpace Z]
    [MeasurableSpace A] [TopologicalSpace F] [TopologicalSpace Z] [TopologicalSpace A]
    (μ : ℕ → Measure (F × Z)) (k : ℕ → Kernel (F × Z) A)
    (P : Measure ((F × Z) × A)) (q : Kernel F A) : Prop :=
  (∀ n, IsProbabilityMeasure (μ n)) ∧ (∀ n, IsMarkovKernel (k n)) ∧
  S09.FiniteWeakly (fun n => μ n ⊗ₘ k n) P ∧
  ∀ u : F × Z → ℝ, Continuous u → Bornology.IsBounded (range u) →
    ∀ v : A → ℝ, Continuous v → Bornology.IsBounded (range v) →
      Tendsto (fun n => ∫ x, u x * (∫ a, v a ∂k n x) ∂μ n) atTop
        (𝓝 (∫ x, u x * (∫ a, v a ∂q x.1) ∂P.map Prod.fst))

/-- The separated product assertion uses complete finite cylinders. -/
def ProductKernel {F Y : Type*} [MeasurableSpace F] [MeasurableSpace Y]
    (K : Kernel F (ℕ → Y)) (separated : Finset ℕ → Prop) : Prop :=
  ∀ s : Finset ℕ, separated s → ∀ A : ℕ → Set Y,
    (∀ i, MeasurableSet (A i)) → ∀ x,
      K x {z | ∀ i ∈ s, z i ∈ A i} =
        ∏ i ∈ s, K x {z | z i ∈ A i}

def ProductsGiven {Ω F Y : Type*} [MeasurableSpace Ω] [MeasurableSpace F]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    (P : Measure Ω) [IsFiniteMeasure P] (fields : Ω → F) (Z : Ω → ℕ → Y)
    (separated : Finset ℕ → Prop) : Prop :=
  ∀ᵐ f ∂P.map fields, ∀ s : Finset ℕ, separated s →
    ∀ A : ℕ → Set Y, (∀ i, MeasurableSet (A i)) →
      condDistrib Z fields P f {z | ∀ i ∈ s, z i ∈ A i} =
        ∏ i ∈ s, condDistrib Z fields P f {z | z i ∈ A i}

example {C : Type*} [DecidableEq C] (children : C → ℕ → List C) :
    survey [] children 0 = [] := by simp [survey]
example {C : Type*} (c : C) (children : C → ℕ → List C) :
    Discoverable [c] children c := ⟨c, by simp, Relation.ReflTransGen.refl⟩
end CriticalFK.S16
