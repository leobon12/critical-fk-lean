import CriticalFK.S16DefsSurvey
import CriticalFK.S16DefsConformal
import CriticalFK.S13DefsReference
import CriticalFK.P04Sampler
import CriticalFK.S11DefsPools

/-! General kernel statements retain generality. The stable-sampler input is
explicit because weak marginal convergence alone does not identify a conditional
law. Instantiations must use the same true array, gauge, and cost extraction. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S16

/-- U8.7a, p.150. Fresh iid area marks converge and are distinct. A subsequent
field-dependent gauge is retained in conditioning; recharted readings use the
pushforward of the old conditional profile law with the marks/gauge retained.
from: P8.5, L7.18, L7.20, T7.17. -/
def U8_7a : Prop :=
  (∀ (μ : ℕ → Measure ST2.Sphere) (ν : Measure ST2.Sphere),
    S09.FiniteWeakly μ ν → 0 < ν univ → (∀ x, ν {x} = 0) →
    S09.FiniteWeakly (fun n => areaMarkSampler (μ n) 3) (areaMarkSampler ν 3) ∧
    (∀ᵐ a ∂areaMarkSampler ν 3, Function.Injective a)) ∧
  (∀ (F Z A Y : Type) [MeasurableSpace F] [MeasurableSpace Z]
    [StandardBorelSpace Z] [Nonempty Z] [MeasurableSpace A] [MeasurableSpace Y]
    (μ : Measure (F × Z)) [IsProbabilityMeasure μ]
    (q : Kernel F A) [IsMarkovKernel q] (g : (F × A) × Z → Y),
    Measurable g →
    ((μ ⊗ₘ q.prodMkRight Z).map (fun p => ((p.1.1,p.2), g ((p.1.1,p.2),p.1.2)))) =
      ((μ.map Prod.fst ⊗ₘ q) ⊗ₘ S13.kernelOrZero
        (fun fa => (condDistrib Prod.snd Prod.fst μ fa.1).map
          (fun z => g (fa,z)))).map (fun p => p))

/-- P8.7, pp.151–153. Revealing the entire auxiliary record leaves the true
profile law unchanged, and kernels on separated strict observations multiply.
from: L8.6, U8.7a, U8.7b, U8.7c, U8.7d, U8.7e, T7.17, L7.18, L7.20.
General fallback: the full auxiliary record is supplied with its stable joint
sampler approximation, never with just marginal or pairwise independence. -/
def P8_7 : Prop :=
  ∀ (Ω F Y A : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace F] [TopologicalSpace F] [PolishSpace F] [BorelSpace F]
    [MeasurableSpace Y] [TopologicalSpace Y] [PolishSpace Y] [BorelSpace Y] [Nonempty Y]
    [MeasurableSpace A] [TopologicalSpace A] [PolishSpace A] [BorelSpace A] [Nonempty A]
    (P : Measure Ω) [IsProbabilityMeasure P] (F₀ : Ω → F) (Z : Ω → ℕ → Y) (aux : Ω → A)
    (μ : ℕ → Measure (F × (ℕ → Y))) (k : ℕ → Kernel (F × (ℕ → Y)) A)
    (q : Kernel F A) [IsMarkovKernel q] (separated : Finset ℕ → Prop),
    Measurable F₀ → Measurable Z → Measurable aux →
    StableSampler μ k (P.map (fun ω => ((F₀ ω,Z ω),aux ω))) q →
    ProductsGiven P (fun ω => (F₀ ω,aux ω)) Z separated →
      condDistrib Z (fun ω => (F₀ ω,aux ω)) P
        =ᵐ[P.map (fun ω => (F₀ ω,aux ω))] (condDistrib Z F₀ P).prodMkRight A ∧
      ProductsGiven P F₀ Z separated

/-- U8.7b, p.152. A sampler whose law given fields and the ENTIRE true array
is field-only is conditionally independent of that array, in both directions.
from: none. Exact P04 contract, with all standard-Borel and measurability data. -/
def U8_7b : Prop :=
  ∀ (Ω F Z A : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace F] [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    (P : Measure Ω) [IsProbabilityMeasure P] (F₀ : Ω → F) (Z₀ : Ω → Z) (A₀ : Ω → A)
    (hF : Measurable F₀), Measurable Z₀ → Measurable A₀ →
    ∀ q : Kernel F A, IsMarkovKernel q → FieldOnlySampler P F₀ Z₀ A₀ q →
      A₀ ⟂ᵢ[F₀,hF;P] Z₀ ∧
      condDistrib Z₀ (fun ω => (F₀ ω,A₀ ω)) P
        =ᵐ[P.map (fun ω => (F₀ ω,A₀ ω))] (condDistrib Z₀ F₀ P).prodMkRight A

/-- U8.7c, p.152. Stable localized central sampling identifies its joint
conditional law with the true outputs retained. This is the repaired general
joint-limit lemma, used for the occurrence-counting/opposite-end/phase sampler.
from: E3.1, P5.9, P5.16, P5.17, P5.18, P8.5, L8.6, U8.7b.
The side-area and boundary-length continuity verification is a separate clause below. -/
def StableSamplerIdentification : Prop :=
  ∀ (F Z A : Type) [MeasurableSpace F] [TopologicalSpace F] [PolishSpace F] [BorelSpace F]
    [MeasurableSpace Z] [TopologicalSpace Z] [PolishSpace Z] [BorelSpace Z]
    [MeasurableSpace A] [TopologicalSpace A] [PolishSpace A] [BorelSpace A]
    (μ : ℕ → Measure (F × Z)) (k : ℕ → Kernel (F × Z) A)
    (P : Measure ((F × Z) × A)) [IsProbabilityMeasure P]
    (q : Kernel F A) [IsMarkovKernel q], StableSampler μ k P q →
      P = (P.map Prod.fst) ⊗ₘ q.prodMkRight Z

/-- Additional geometric sampler continuity obligation for U8.7c. Occurrences
are matched by Fin l; their geometric wall/loop records can be appended by a
jointly converging map. All side masses, phase measures and separation cuts
are retained, not just total perimeter or unlabelled loop convergence. -/
def CentralSamplerContinuity : Prop :=
  ∀ (l : ℕ) (loops : ℕ → Measure (Fin l)) (loops₀ : Measure (Fin l))
    (plus minus : ℕ → Fin l → Measure ST2.Sphere)
    (plus₀ minus₀ : Fin l → Measure ST2.Sphere)
    (phase : ℕ → Fin l → Measure ℝ) (phase₀ : Fin l → Measure ℝ)
    (E : Set (ST2.Sphere × ST2.Sphere)),
    MeasurableSet E → S09.FiniteWeakly loops loops₀ → 0 < loops₀ univ →
    (∀ i, S09.FiniteWeakly (fun n => plus n i) (plus₀ i) ∧
      S09.FiniteWeakly (fun n => minus n i) (minus₀ i) ∧
      S09.FiniteWeakly (fun n => phase n i) (phase₀ i) ∧
      0 < (plus₀ i).prod (minus₀ i) E ∧
      (plus₀ i).prod (minus₀ i) (frontier E) = 0 ∧ 0 < phase₀ i univ) →
    S09.FiniteWeakly
      (fun n => centralSampler (loops n) (plus n) (minus n) (phase n) E)
      (centralSampler loops₀ plus₀ minus₀ phase₀ E)

/-- Conditional-law form of the stable joint-limit identity, with the same
underlying Ω and the full retained output Z. from: StableSamplerIdentification. -/
def StableSamplerToConditional : Prop :=
  ∀ (Ω F Z A : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace F] [TopologicalSpace F] [PolishSpace F] [BorelSpace F]
    [MeasurableSpace Z] [TopologicalSpace Z] [PolishSpace Z] [BorelSpace Z] [Nonempty Z]
    [MeasurableSpace A] [TopologicalSpace A] [PolishSpace A] [BorelSpace A] [Nonempty A]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (fields : Ω → F) (profiles : Ω → Z) (aux : Ω → A)
    (μ : ℕ → Measure (F × Z)) (k : ℕ → Kernel (F × Z) A)
    (q : Kernel F A) [IsMarkovKernel q],
    Measurable fields → Measurable profiles → Measurable aux →
    StableSampler μ k (P.map (fun ω => ((fields ω,profiles ω),aux ω))) q →
    FieldOnlySampler P fields profiles aux q

/-- U8.7c, p.152: the joint sampler identity AND the continuity of the
full marked occurrence/side-area/phase sampler.
from: E3.1, P5.9, P5.16–P5.18, P8.5, L8.6, U8.7b. -/
def U8_7c : Prop := StableSamplerIdentification ∧ CentralSamplerContinuity ∧
  StableSamplerToConditional

/-- U8.7d, pp.152–153. A fair finite-round survey exhausts every complete
caller visible through a finite chain of ordinary-target/cutoff observations.
Intrinsic identities are deduplicated, and discovery uses no fresh source.
from: P5.3, P5.11, P5.16, P6.1.
General fallback: geometric visibility includes negative empty-interval births;
it must be verified on the owner's canonical caller hierarchy, not inferred from J1. -/
def U8_7d : Prop :=
  ∀ (C : Type) [DecidableEq C] (roots : List C) (children : C → ℕ → List C),
    (∀ n, (survey roots children n).Nodup) ∧
    (∀ n c, c ∈ survey roots children n → c ∈ survey roots children (n+1)) ∧
    (∀ c, Discoverable roots children c ↔ ∃ n, c ∈ survey roots children n) ∧
    ∀ (F : Type) [MeasurableSpace F] [MeasurableSpace C]
      [DiscreteMeasurableSpace C] [Countable C] (read : F → C → ℕ → List C),
      (∀ c k, Measurable (fun f => read f c k)) →
      ∀ n, Measurable (fun f => survey roots (read f) n)

/-- U8.7e, p.153. Sequential field/history-only source kernels remove the
whole countable adaptive family; every prefix and the central data are retained.
from: U8.7b, U8.7d, P5.16, L8.6.
The geometric kernel is ν_D/ν_D(∂D) on a positive finite birth, including
negative births. Zero-perimeter objects have no fresh draw. -/
def SequentialSourceRemoval : Prop :=
  ∀ (Ω F Z C E : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace F] [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    [MeasurableSpace C] [StandardBorelSpace C] [Nonempty C]
    [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (fields : Ω → F) (profiles : Ω → Z) (central : Ω → C) (source : Ω → ℕ → E)
    (q₀ : Kernel F C) [IsMarkovKernel q₀]
    (q : (n : ℕ) → Kernel (F × C × (Fin n → E)) E),
    Measurable fields → Measurable profiles → Measurable central → Measurable source →
    FieldOnlySampler P fields profiles central q₀ →
    (∀ n, IsMarkovKernel (q n)) →
    (∀ n, FieldOnlySampler P
      (fun ω => (fields ω, central ω, sourcePrefix (source ω) n)) profiles
      (fun ω => source ω n) (q n)) →
    ∃ qAll : Kernel F (C × (ℕ → E)), IsMarkovKernel qAll ∧
      FieldOnlySampler P fields profiles (fun ω => (central ω,source ω)) qAll ∧
      condDistrib profiles (fun ω => (fields ω,(central ω,source ω))) P
        =ᵐ[P.map (fun ω => (fields ω,(central ω,source ω)))]
          (condDistrib profiles fields P).prodMkRight (C × (ℕ → E))

/-- Normalized boundary occurrence measures converge, not merely their masses.
from: P5.16, boundary-label convergence. -/
def BoundarySamplerContinuity : Prop :=
  ∀ (X : Type) [MeasurableSpace X] [TopologicalSpace X] [PolishSpace X] [BorelSpace X]
    (ν : ℕ → Measure X) (ν₀ : Measure X), S09.FiniteWeakly ν ν₀ → 0 < ν₀ univ →
      S09.FiniteWeakly (fun n => S11.lengthSampling (ν n)) (S11.lengthSampling ν₀)

/-- U8.7e, p.153: full sequential removal, including boundary-kernel convergence.
from: U8.7b, U8.7d, P5.16, L8.6. -/
def U8_7e : Prop := SequentialSourceRemoval ∧ BoundarySamplerContinuity

/-- Product assembly used in P8.7; averaging arbitrary product kernels would
be false. Here the entire conditional array law is unchanged. -/
def ProductRemoval : Prop :=
  ∀ (Ω F Y A : Type) [MeasurableSpace Ω] [MeasurableSpace F]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] [MeasurableSpace A]
    (P : Measure Ω) [IsProbabilityMeasure P] (F₀ : Ω → F) (Z : Ω → ℕ → Y) (aux : Ω → A)
    (separated : Finset ℕ → Prop), Measurable F₀ → Measurable Z → Measurable aux →
    (condDistrib Z (fun ω => (F₀ ω,aux ω)) P
      =ᵐ[P.map (fun ω => (F₀ ω,aux ω))] (condDistrib Z F₀ P).prodMkRight A) →
    ProductsGiven P (fun ω => (F₀ ω,aux ω)) Z separated → ProductsGiven P F₀ Z separated

end CriticalFK.S16
