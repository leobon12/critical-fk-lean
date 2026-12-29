import CriticalFK.S20DefsPassageData

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace CriticalFK.S20

/-- L10.14 (complete-record comparison), pp.187–189. At a uniform log scale,
null probabilities transfer for the SAME raw record, including its own helper
payload and both anchors. from: L10_4, L5_10, U10_3_helpers,
U10_3_liftEntropy, U10_4_record, U10_4_conflicts, U10_4_entropy, U10_4_binary.
The supplied actual reader includes finite colors, <=2d masks and dummy outputs;
no independence of alternative complete helper payloads is a premise. -/
def L10_14_transfer {M : Type} [MeasurableSpace M] [Countable M] (E : PassageModel M) : Prop :=
  ∀ A : ℕ → Set (BufferedRecord DiskPayload),
    (∀ n, MeasurableSet (A n) ∧ A n ⊆ E.regular n) →
    Tendsto (fun n => E.reference n (A n)) atTop (𝓝 0) →
    Tendsto (fun n => E.lifted n (A n)) atTop (𝓝 0)

/-- L10.14 (well-defined observation), pp.187–189. Reading the actual finite
payload is measurable; every retained regular record is realizable. This rules
out a vacuous universal-completion argument. from: U10_4_record, L10_11. -/
def L10_14_reading {M : Type} [MeasurableSpace M] [Countable M] (E : PassageModel M) : Prop :=
  ∀ n, Measurable (E.read n) ∧ MeasurableSet (E.regular n) ∧
    ∀ᵐ R ∂(E.lifted n).restrict (E.regular n), (E.completions n R).Nonempty

/-- L10.14, pp.187–189. Complete masked-record null transfer.
from: L10_4, L5_10, U10_3_helpers, U10_3_liftEntropy, U10_4_record,
U10_4_conflicts, U10_4_entropy, U10_4_binary; X-KL, X-LatticeStableLLT. -/
def L10_14 {M : Type} [MeasurableSpace M] [Countable M] (E : PassageModel M) : Prop :=
  L10_14_reading E ∧ L10_14_transfer E

/-- One of the three ordinary synthesis recipes. Domination is of finite
measures on the UNCHANGED full record, not conditional equality at an exact
offset, and the lower constant is uniform in every allowed varying scale.
from: E5_1, L5_10, P5_11, U10_5_localMass, U10_3_ring, P5_3, D7_1, L7_2. -/
def SyntheticMinorization {M : Type} [MeasurableSpace M] [Countable M]
    (E : PassageModel M) (kind : Fin 3) : Prop :=
  ∃ c : ℝ≥0∞, 0 < c ∧ c < ∞ ∧ ∀ᶠ n in atTop,
    c • (E.reference n).restrict
      (E.regular n ∩ {R | transferClass R.tags.transfer = kind}) ≤
      ((E.ordinary n).restrict (E.buffered n)).map (E.read n)

/-- L10.15 (ordinary realization), pp.189–191. The synthetic laws are
ordinary probability experiments and all prescribed omitted-data buffers are
measurable. The targeted branch and source/target kernels are the supplied
ordinary ones, not the balanced/lifted law. from: P5_11, D7_1, L7_2, P5_3. -/
def L10_15_ordinary {M : Type} [MeasurableSpace M] [Countable M] (E : PassageModel M) : Prop :=
  ∀ n, IsProbabilityMeasure (E.ordinary n) ∧
    MeasurableSet (E.buffered n) ∧ Measurable (E.read n) ∧
    ∀ᵐ m ∂(E.ordinary n).restrict (E.buffered n),
      m ∈ E.completions n (E.read n m)

/-- L10.15, pp.189–191. Uniform reverse domination on inset buffered
records for wall/direct, positive-ring, and negative/survivor recipes.
from: E5_1, L5_10, P5_11, U10_4_record, U10_5_localMass, U10_3_ring,
P5_3, D7_1, L7_2. Complete raw fillings and both helper anchors are retained. -/
def L10_15 {M : Type} [MeasurableSpace M] [Countable M] (E : PassageModel M) : Prop :=
  L10_15_ordinary E ∧ SyntheticMinorization E 0 ∧
    SyntheticMinorization E 1 ∧ SyntheticMinorization E 2

/-- L10.16 (finite-certificate probability form), pp.191–196. Any diverging
deterministic multiple of B(P) suffices with ordinary buffered probability
tending to one. ONE certificate works in ALL completions.
from: L10_15, U10_5_nearFar, U10_5_corridor, U10_5_stars,
U10_5_pairings, U10_5_cap, U10_5_transfer.
Repair: no uniform deterministic K over all finite records is asserted. -/
def L10_16_probability {M : Type} [MeasurableSpace M] [Countable M] (E : PassageModel M) : Prop :=
  ∀ K : ℕ → ℝ, Tendsto K atTop atTop →
    Tendsto (fun n => (E.ordinary n).restrict (E.buffered n)
      {m | E.read n m ∈ witnessFailure E n (K n * E.costUnit (E.perimeterUnit n))})
      atTop (𝓝 0)

/-- L10.16 (measurability), pp.191–196. Finite universal witnesses use the
countable completion space, including zero-completion records explicitly.
from: U10_4_record, U10_5_pairings. -/
def L10_16_measurable {M : Type} [MeasurableSpace M] [Countable M] (E : PassageModel M) : Prop :=
  ∀ n K, MeasurableSet (witnessFailure E n K) ∧
    MeasurableSet {m | E.read n m ∈ witnessFailure E n K}

/-- L10.16, pp.191–196. The finite probability formulation is equivalent to
the almost-sure eventual statement along good ordinary subextractions.
from: L10_15, U10_5_nearFar, U10_5_corridor, U10_5_stars,
U10_5_pairings, U10_5_cap, U10_5_transfer. -/
def L10_16 {M : Type} [MeasurableSpace M] [Countable M] (E : PassageModel M) : Prop :=
  L10_16_measurable E ∧ L10_16_probability E

/-- U10.5.failure, p.196. Nonexistence of a completion-universal certificate
is measurable, elementary-reference-null and lifted-null, at the ACTUAL
good-time budget. from: L10_15, L10_16, L10_14, U10_4_binary.
It is not the event that just one sampled completion has no witness. -/
def U10_5_failure {M : Type} [MeasurableSpace M] [Countable M] (E : PassageModel M) : Prop :=
  let F := fun n => E.regular n ∩
    witnessFailure E n (goodBudget E.scales E.costUnit (E.parameters n))
  (∀ n, MeasurableSet (F n)) ∧
    Tendsto (fun n => E.reference n (F n)) atTop (𝓝 0) ∧
    Tendsto (fun n => E.lifted n (F n)) atTop (𝓝 0)

end CriticalFK.S20
