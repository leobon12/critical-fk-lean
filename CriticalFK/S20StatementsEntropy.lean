import CriticalFK.S20DefsEntropy
import CriticalFK.S20DefsRecords

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace CriticalFK.S20

/-- E10.1, p.182. Conditioning on one deterministic interval and then sampling
bad addresses with replacement gives the displayed counting density.
Put h = B' N and t = tau (b-1) N. from: D10_8.
Repair: the zero-mass event is excluded; the interval is fixed before sampling. -/
def E10_1 : Prop :=
  ∀ {X A : Type} [MeasurableSpace X] [MeasurableSpace A]
    [Countable A] [MeasurableSingletonClass A]
    (P : Measure X) [IsProbabilityMeasure P] (E : Set X)
    (bad : X → Finset A) (candidates : Finset A) (d : ℕ) (h t : ℝ),
    MeasurableSet E → (∀ a, MeasurableSet {x | a ∈ bad x}) →
    (∀ x, bad x ⊆ candidates) → 0 ≤ h → 0 ≤ t →
    ENNReal.ofReal (Real.exp (-h)) ≤ P E →
    (∀ x ∈ E, Real.exp t < ((bad x).card : ℝ)) →
    IsProbabilityMeasure (badAddressLift P E bad d) ∧
    Measurable (liftDensity P E bad d) ∧
    badAddressLift P E bad d =
      (P.prod Measure.count).withDensity (liftDensity P E bad d) ∧
    (∀ z, liftDensity P E bad d z ≤ ENNReal.ofReal (Real.exp (h - d * t))) ∧
    (∀ᵐ z ∂badAddressLift P E bad d, z.1 ∈ E ∧ ∀ i, z.2 i ∈ bad z.1)

/-- U10.3.liftEntropy, pp.181–182. The exact entropy against independent
uniform candidate addresses is log(1/P(E)) + d E log(M/K), hence O(N).
from: E10_1, X-KL. Repetitions do not create independent geometric paths. -/
def U10_3_liftEntropy : Prop :=
  ∀ {X A : Type} [MeasurableSpace X] [MeasurableSpace A]
    [Countable A] [MeasurableSingletonClass A]
    (P : Measure X) [IsProbabilityMeasure P] (E : Set X)
    (bad : X → Finset A) (candidates : Finset A) (d : ℕ) (h : ℝ),
    MeasurableSet E → (∀ a, MeasurableSet {x | a ∈ bad x}) →
    candidates.Nonempty → (∀ x, bad x ⊆ candidates) →
    (∀ x ∈ E, (bad x).Nonempty) → 0 ≤ h →
    ENNReal.ofReal (Real.exp (-h)) ≤ P E →
    entropy (badAddressLift P E bad d) (addressReference P candidates d) =
      ENNReal.ofReal (Real.log (1 / (P E).toReal) + d *
        ∫ z, Real.log ((candidates.card : ℝ) / (bad z.1).card)
          ∂badAddressLift P E bad d) ∧
    entropy (badAddressLift P E bad d) (addressReference P candidates d) ≤
      ENNReal.ofReal (h + d * Real.log candidates.card)

/-- Auxiliary kernels and independent phases preserve the full lift entropy.
from: X-KL. This is a general kernel assertion, including continuous auxiliaries. -/
def CommonKernel_entropy : Prop :=
  ∀ {X U : Type} [MeasurableSpace X] [MeasurableSpace U]
    [StandardBorelSpace U] (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (K : Kernel X U) [IsMarkovKernel K],
    entropy (extendLaw Q K) (extendLaw P K) = entropy Q P

/-- U10.4.conflicts, p.187. A loop-free finite graph given by at most one
outgoing aperture query per vertex has a three-coloring. from: U10_4_record.
General deterministic form; the application discards self-queries first. -/
def U10_4_conflicts : Prop :=
  ∀ (n : ℕ) (next : Fin n → Option (Fin n)),
    (∀ i, next i ≠ some i) → ∃ color : Fin n → Fin 3,
      ∀ i j, next i = some j → color i ≠ color j

/-- U10.4.entropy, p.188. A richer prior may be forgotten after comparing
the newly queried vector to a kernel depending only on the retained prior.
from: U10_3_liftEntropy, X-KL. The log identity is asserted only with the
integrability needed for real arithmetic; no subtraction of infinities. -/
def U10_4_entropy : Prop :=
  ∀ {Z R U : Type} [MeasurableSpace Z] [MeasurableSpace R] [MeasurableSpace U]
    [StandardBorelSpace Z] [StandardBorelSpace R] [StandardBorelSpace U]
    (PZ QZ : Measure Z) (ν : Measure R)
    [IsProbabilityMeasure PZ] [IsProbabilityMeasure QZ] [IsProbabilityMeasure ν]
    (PK QK : Kernel Z U) (K : Kernel R U)
    [IsMarkovKernel PK] [IsMarkovKernel QK] [IsMarkovKernel K]
    (f : Z → R) (hf : Measurable f),
    entropy ((QZ ⊗ₘ QK).map (fun z => (f z.1, z.2))) (ν ⊗ₘ K) ≤
      entropy (QZ.map f) ν + conditionalEntropy QZ QK (K.comap f hf) ∧
    conditionalEntropy QZ QK PK ≤ entropy (QZ ⊗ₘ QK) (PZ ⊗ₘ PK) ∧
    (conditionalEntropy QZ QK PK < ∞ →
      conditionalEntropy QZ QK (K.comap f hf) < ∞ →
      (∀ᵐ z ∂QZ, PK z ≪ K (f z)) →
      Integrable (fun z : Z × U => llr (PK z.1) (K (f z.1)) z.2) (QZ ⊗ₘ QK) →
      (conditionalEntropy QZ QK (K.comap f hf)).toReal =
        (conditionalEntropy QZ QK PK).toReal +
          logKernelCost QZ QK PK (K.comap f hf))

/-- U10.4.binary, p.189. Bounded KL transfers events of vanishing reference
probability; zero-probability events are included. from: U10_4_entropy, X-KL.
This gives null transfer, not bounded density. -/
def U10_4_binary : Prop :=
  (∀ {X : Type} [MeasurableSpace X] (Q P : Measure X)
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P]
    (A : Set X) (C : ℝ), MeasurableSet A → 0 ≤ C →
    entropy Q P ≤ ENNReal.ofReal C →
    (P A = 0 → Q A = 0) ∧
    (0 < P A → P A < 1 →
      (Q A).toReal * Real.log (1 / (P A).toReal) ≤ C + Real.log 2)) ∧
  (∀ {X : Type} [MeasurableSpace X] (Q P : ℕ → Measure X),
    (∀ n, IsProbabilityMeasure (Q n)) → (∀ n, IsProbabilityMeasure (P n)) →
    (∃ C : ℝ≥0∞, C < ∞ ∧ ∀ n, entropy (Q n) (P n) ≤ C) → NullTransfer Q P)

/-- U10.4.record, pp.185–187. Exact buffered completions and universal finite
witness predicates are measurable on the discrete record space.
from: L10_11, U10_3_aperture, U10_3_ring, U10_3_interference.
Repair: the class is countable, uses both anchors, and may be empty. -/
def U10_4_record : Prop :=
  ∀ {Raw M W : Type} [Countable Raw] [Countable M] [Countable W]
    (realizes : M → Prop) (read : M → BufferedRecord Raw) (b : M → BufferData)
    (c : RecordRegime) (r P : ℝ) (works : BufferedRecord Raw → W → M → Prop),
    Countable (BufferedRecord Raw) ∧
    (∀ m, realizes m → Buffered c r P (b m) (read m).helper.isSome
      (decide ((read m).tags.transfer ≠ .none)) false →
      m ∈ completions realizes read b c r P (read m)) ∧
    MeasurableSet {R | (completions realizes read b c r P R).Nonempty} ∧
    MeasurableSet {R | ∃ w, ∀ m ∈ completions realizes read b c r P R, works R w m} ∧
    MeasurableSet {R | (completions realizes read b c r P R).Nonempty ∧
      ¬ ∃ w, ∀ m ∈ completions realizes read b c r P R, works R w m}

end CriticalFK.S20
