import IGBlueprint.Lib.N5_3IndependentKernel
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Probability.Kernel.Composition.WithDensity

/-! Definitions for Lemma 7.13 and the abstract part of Theorem 7.17.
All products are finite, including the empty product. The payload spaces may themselves
encode countably many tests. Conditional laws are expressed by joint-measure identities. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace CriticalFK.F08

variable {ι X : Type} [Fintype ι] [MeasurableSpace X]
  {U : ι → Type} [∀ i, MeasurableSpace (U i)]

/-- Independent kernels with a shared input. -/
def piKernel (κ : ∀ i, Kernel X (U i)) [∀ i, IsMarkovKernel (κ i)] :
    Kernel X (∀ i, U i) where
  toFun x := Measure.pi (fun i => κ i x)
  measurable' := by
    simp_rw [← Measure.infinitePi_eq_pi]
    exact IGBlueprint.Lib.N5_3.measurable_infinite_kernel κ

instance piKernel_markov (κ : ∀ i, Kernel X (U i)) [∀ i, IsMarkovKernel (κ i)] :
    IsMarkovKernel (piKernel κ) := ⟨fun _ => inferInstanceAs (IsProbabilityMeasure (Measure.pi _))⟩

@[simp] theorem piKernel_apply (κ : ∀ i, Kernel X (U i))
    [∀ i, IsMarkovKernel (κ i)] (x : X) :
    piKernel κ x = Measure.pi (fun i => κ i x) := rfl

section Projection
variable {A V G : Type} [MeasurableSpace A] [MeasurableSpace V] [MeasurableSpace G]

/-- Joint law of a measurable reading and its payload, with parameters retained in the input. -/
def readKernel (κ : Kernel A V) (g : A × V → G) : Kernel A (G × V) :=
  (Kernel.id ×ₖ κ).map (fun z => (g z, z.2))

theorem readKernel_markov (κ : Kernel A V) [IsMarkovKernel κ]
    (g : A × V → G) (hg : Measurable g) : IsMarkovKernel (readKernel κ g) :=
  Kernel.IsMarkovKernel.map _ (hg.prodMk measurable_snd)

/-- A jointly measurable reference version, also at null parameter values. -/
def posterior [StandardBorelSpace V] [Nonempty V] [StandardBorelSpace G]
    (κ : Kernel A V) [IsMarkovKernel κ] (g : A × V → G) (hg : Measurable g) :
    Kernel (A × G) V :=
  letI := readKernel_markov κ g hg
  (readKernel κ g).condKernel

instance posterior_markov [StandardBorelSpace V] [Nonempty V] [StandardBorelSpace G]
    (κ : Kernel A V) [IsMarkovKernel κ] (g : A × V → G) (hg : Measurable g) :
    IsMarkovKernel (posterior κ g hg) := by
  unfold posterior
  infer_instance
end Projection

section Blocks
variable {S I G : ι → Type} [∀ i, MeasurableSpace (S i)]
  [∀ i, MeasurableSpace (I i)] [∀ i, MeasurableSpace (G i)]
  [∀ i, StandardBorelSpace (U i)] [∀ i, Nonempty (U i)]
  [∀ i, StandardBorelSpace (G i)]

/-- A block's reference law given its own parameter, entry instruction, and actual reading. -/
def blockPosterior (μ : ∀ i, Measure (S i × U i)) [∀ i, IsFiniteMeasure (μ i)]
    (g : ∀ i, U i × I i → G i) (hg : ∀ i, Measurable (g i)) (i : ι) :
    Kernel ((S i × I i) × G i) (U i) :=
  posterior ((μ i).condKernel.comap Prod.fst measurable_fst)
    (fun z => g i (z.2, z.1.2)) ((hg i).comp (measurable_snd.prodMk measurable_fst.snd))

instance blockPosterior_markov (μ : ∀ i, Measure (S i × U i))
    [∀ i, IsFiniteMeasure (μ i)] (g : ∀ i, U i × I i → G i)
    (hg : ∀ i, Measurable (g i)) (i : ι) : IsMarkovKernel (blockPosterior μ g hg i) := by
  unfold blockPosterior
  infer_instance

/-- Payload law before the actual continuation projections are revealed. -/
def priorKernel (μ : ∀ i, Measure (S i × U i)) [∀ i, IsFiniteMeasure (μ i)]
    (p : ∀ i, X → S i) (hp : ∀ i, Measurable (p i)) : Kernel X (∀ i, U i) :=
  piKernel (fun i => (μ i).condKernel.comap (p i) (hp i))

instance priorKernel_markov (μ : ∀ i, Measure (S i × U i)) [∀ i, IsFiniteMeasure (μ i)]
    (p : ∀ i, X → S i) (hp : ∀ i, Measurable (p i)) :
    IsMarkovKernel (priorKernel μ p hp) := by unfold priorKernel; infer_instance

/-- The product in (7.2); its i-th factor reads only `(S_i,I_i,G_i)`. -/
def posteriorKernel (μ : ∀ i, Measure (S i × U i)) [∀ i, IsFiniteMeasure (μ i)]
    (g : ∀ i, U i × I i → G i) (hg : ∀ i, Measurable (g i))
    (p : ∀ i, X → S i) (hp : ∀ i, Measurable (p i))
    (e : ∀ i, X → I i) (he : ∀ i, Measurable (e i)) : Kernel (X × (∀ i, G i)) (∀ i, U i) :=
  piKernel (fun i => (blockPosterior μ g hg i).comap
    (fun z => ((p i z.1, e i z.1), z.2 i))
    (((hp i).prodMk (he i)).comp measurable_fst |>.prodMk
      ((measurable_pi_apply i).comp measurable_snd)))

instance posteriorKernel_markov (μ : ∀ i, Measure (S i × U i))
    [∀ i, IsFiniteMeasure (μ i)] (g : ∀ i, U i × I i → G i)
    (hg : ∀ i, Measurable (g i)) (p : ∀ i, X → S i) (hp : ∀ i, Measurable (p i))
    (e : ∀ i, X → I i) (he : ∀ i, Measurable (e i)) :
    IsMarkovKernel (posteriorKernel μ g hg p hp e he) := by
  unfold posteriorKernel
  infer_instance
end Blocks

/-- Add exterior data using only the current shared parameter, then retain it in the parameter. -/
def extend {V Z : Type} [MeasurableSpace V] [MeasurableSpace Z]
    (P : Measure (X × V)) (q : Kernel X Z) : Measure ((X × Z) × V) :=
  (P ⊗ₘ q.comap Prod.fst measurable_fst).map (fun z => ((z.1.1, z.2), z.1.2))

/-- Normalize a nonnegative density; the theorems require finite, positive mass. -/
def tilt (ρ : Measure X) (w : X → ℝ≥0∞) : Measure X :=
  (∫⁻ x, w x ∂ρ)⁻¹ • ρ.withDensity w

/-- Separately read the actual continuations with the exterior-determined entry instructions. -/
def readings {I G : ι → Type} (g : ∀ i, U i × I i → G i)
    (e : ∀ i, X → I i) (z : X × (∀ i, U i)) : ∀ i, G i :=
  fun i => g i (z.2 i, e i z.1)

/-- Reveal shared data and the actual projections, retaining the entire payload. -/
def reveal {V Y : Type} [MeasurableSpace V] [MeasurableSpace Y]
    (P : Measure (X × V)) (f : X × V → Y) : Measure ((X × Y) × V) :=
  P.map (fun z => ((z.1, f z), z.2))

end CriticalFK.F08
