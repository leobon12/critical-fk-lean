import CriticalFK.S20DefsSlotQueries
import CriticalFK.S20DefsTests
import CriticalFK.S20DefsHelpers
import Mathlib.MeasureTheory.Constructions.Pi

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.S20

/-- L10.11 (persistence part), pp.180–181. A threshold-clear occurrence
sublist survives every exact S08 operation, including k=1,2 and j=0.
from: E3_3, E5_1. Root pinches never identify occurrence names. -/
def L10_11_persistence : Prop :=
  ∀ (b : S08.SlotFrame) (w : List S08.SlotInstruction) (s : F14.Side) (I : List ℕ),
    ClearHistory s I b w → ∀ c ∈ S08.exploreSlots b w, I.Sublist (c.sideList s)

/-- L10.11 (transfer tables), pp.180–181. The two ring insertion orientations
and the reversed negative-disk labels use the same prescribed corner rule.
from: E3_3, E5_1. Statements concern labeled occurrences before quotienting. -/
def L10_11_transfer : Prop :=
  (∀ (b : S08.SlotFrame) (s : F14.Side) (k : ℕ) (xs : List ℕ) (coincide : Bool)
    (c : S08.SlotFrame), 2 ≤ k →
    S08.faceSlots b s k xs coincide = some c →
    c.sideList s = b.sideList s ++ xs.dropLast ∧
    c.sideList s.other = b.sideList s.other ∧ xs.getLast? = some c.active) ∧
  (∀ (b : S08.SlotFrame) (s : F14.Side) (j paired : ℕ) (c : S08.SlotFrame),
    S08.bridgeSlots b s j paired = some c →
    c.sideList s = (b.sideList s).take ((b.sideList s).length - j - 2) ∧
    c.sideList s.other = b.sideList s.other) ∧
  (∀ (b : S08.SideLengths) (s : F14.Side) (h k : ℕ),
    h ≤ k → k ≤ b.get s →
    S08.detachedHeight b s h - S08.detachedHeight b s k = k - h)

/-- L10.11, pp.180–181. Exact ordinary-list persistence and transfer.
from: E3_3, E5_1; decomposed into the two explicitly named parts above. -/
def L10_11 : Prop := L10_11_persistence ∧ L10_11_transfer

/-- U10.3.helpers, p.182. Adaptive fresh queries retain the full independent
unopened-pool law; the current query cannot reread an exposed interior.
General countable-kernel form used after conditioning on the main skeleton.
from: L10_11, L10_4, E3_3. No independence under the tilted lift is asserted. -/
def FreshQueryProduct : Prop :=
  ∀ {A : Type} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
    (μ : ℕ → Measure A) (P : Measure (ℕ → A)) (next : List (ℕ × A) → ℕ),
    (∀ i, IsProbabilityMeasure (μ i)) → IsProbabilityMeasure P →
    (∀ (I : Finset ℕ) (x : ℕ → A),
      P {w | ∀ i ∈ I, w i = x i} = ∏ i ∈ I, μ i {x i}) → FreshQuery next →
    ∀ (n : ℕ) (h : List (ℕ × A)), h.length = n → FollowsQuery next h →
      P {w | queryHistory next w n = h} = queryAtom μ h ∧
      ∀ (I : Finset ℕ) (x : ℕ → A),
        Disjoint I (h.map Prod.fst).toFinset →
        P {w | queryHistory next w n = h ∧ ∀ i ∈ I, w i = x i} =
          queryAtom μ h * ∏ i ∈ I, μ i {x i}

/-- U10.3.helpers, p.182. The actual original-law helper schedule has the
unopened product Boltzmann kernel and one uniformly bounded raw likelihood
per augmented trajectory. from: L10_11, L10_4, E3_3.
Both kernel identities are CONCLUSIONS, not assumed freshness in a rich prior. -/
def U10_3_helpers {d : ℕ} (E : HelperKernelExperiment d) : Prop :=
  FreshQueryProduct ∧
  (∀ j, IsProbabilityMeasure (E.historyLaw j)) ∧
  (∀ j, E.unusedJoint j = E.historyLaw j ⊗ₘ unusedFillingKernel) ∧
  ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ j,
    (E.augmentedWordJoint j).restrict {z | z.1.available = true} ≤
      C • ((E.historyLaw j).restrict {h | h.available = true} ⊗ₘ helperRawKernel)

/-- U10.5.localMass, p.191. Uniform constrained two-coordinate lattice lower
mass for the actual fair-side (5.1) law. from: E5_1, L5_10.
Repair: an inset box is fixed first; the lower bound is P^-2, not P^-1.
Every integer pair in that box is included, not an unstated sublattice. -/
def U10_5_localMass : Prop :=
  ∀ v lam rounding : ℝ, 0 < v → 0 < lam → 0 ≤ rounding →
    ∃ η c r₀ : ℝ, 0 < η ∧ η < v / 100 ∧ 0 < c ∧ 1 < r₀ ∧
      ∀ r ≥ r₀, let P := (2 / Real.pi ^ 2) * r * Real.log r
      ∀ n : ℕ, |(n : ℝ) - lam * r| ≤ rounding →
      ∀ (shift : Fin 2 → ℝ) (z : Fin 2 → ℤ),
        (∀ a, |shift a| ≤ η * P) → (∀ a, |(z a : ℝ)| ≤ η * P) →
        ENNReal.ofReal (c / P ^ 2) ≤
          S08.rawWordLaw S03.cStar S03.f S03.gTilde n
            {w | ConstrainedOffset w P v shift z}

/-- Additional upper lattice estimate needed in L10.12 and L10.14; the
functional Cauchy limit alone does not imply it. from: E5_1, X-LatticeStableLLT.
Both coordinates are updated by one shared fair side choice. -/
def RawJointUpperMass : Prop :=
  ∀ lam Λ : ℝ, 0 < lam → lam ≤ Λ → ∃ C r₀ : ℝ, 0 < C ∧ 1 < r₀ ∧
    ∀ r ≥ r₀, let P := (2 / Real.pi ^ 2) * r * Real.log r
    ∀ n : ℕ, lam * r ≤ n → (n : ℝ) ≤ Λ * r → ∀ z : Fin 2 → ℤ,
      S08.rawWordLaw S03.cStar S03.f S03.gTilde n
        {w | ∀ a, integerHeight w n a = z a} ≤ ENNReal.ofReal (C / P ^ 2)

/-- U10.3.ring, p.184. Unit-slope chunk comparison survives a polynomial
tilt and polynomially many queries. from: L5_10, E10_1, U10_3_scales.
General measure-domination form; it does not treat tilted runs as independent. -/
def U10_3_ring : Prop :=
  ∀ α β D ε : ℝ, 0 < α → 0 < β → 0 < D → 0 < ε →
    ∀ (p P : ℕ → ℝ) (k : ℕ → ℕ) (Q : ℕ → Measure (List ℕ)),
      Tendsto p atTop atTop →
      (∀ᶠ n in atTop, (p n) ^ α ≤ P n ∧ P n ≤ k n ∧ (k n : ℝ) ≤ (p n) ^ β) →
      (∀ n, Q n ≤ ENNReal.ofReal ((p n) ^ D) • S08.ringLaw S03.f (k n)) →
      Tendsto (fun n => Q n {runs | ∃ a b : ℕ, a ≤ b ∧ b ≤ runs.length ∧
        (b - a : ℕ) ≤ D * P n ∧
        |((runs.take b).sum : ℝ) - (runs.take a).sum - (b - a : ℕ)| > ε * P n})
        atTop (𝓝 0)

end CriticalFK.S20
