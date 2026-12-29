import CriticalFK.S19StatementsEndpoint

/-! Small proof targets making the numbered assemblies genuinely logical.
These are named proposition definitions, not assumed theorems. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology Classical
namespace CriticalFK.S19
open F14

/-- Additional projection/median step for L10.1, p.173.
from: U10_1_coldboxes; X-DG-LFPP. -/
def MedianExponentBound : Prop := ∀ ξ : Ioi (0 : ℝ),
  SupercriticalLQGUniqueness.IsLFPPExponent ξ 2 →
  ∀ t : ℝ, Real.sqrt 2 < t → t < 2 → 1 - 2 * ξ.val ≤ t * ξ.val

/-- Additional separated access target for L10.3, p.173.
from: D10_2, L3_2, E3_3, L5_14. -/
def AncestralAccess (J : ℕ) : Prop := ∀ p, ∃ R : DiskRealization p,
  RealizesBalancedDisk p R ∧ ∀ᵐ x ∂ R.law, TutteAccess x.1 (R.recursion x) J

/-- Additional domination target for L10.4, pp.173–174.
from: U10_4_likelihood. -/
def StoppedDomination : Prop := ∃ C : ℝ, 0 < C ∧ ∃ p₀, ∀ p ≥ p₀, ∀ w,
  wordMass p w ≤ ENNReal.ofReal C * rawStoppedAtom p w

/-- Additional joint freshness target, pp.173–174. All filling events,
not just total volume, are tested. from: L3_2, D10_2. -/
def StoppedFreshness : Prop :=
  (∀ p > 0, IsProbabilityMeasure (wordLaw p)) ∧
  (∀ p > 0, ∀ w, wordMass p w ≠ 0 → IsProbabilityMeasure (freshFillings (children p w))) ∧
  (∀ p > 0, ∃ R : DiskRealization p, RealizesBalancedDisk p R ∧
    ∀ w, ∀ A : Set FillingState, MeasurableSet A →
      R.law {x | (balancedSegment (R.code x)).word = w ∧ R.fillings x ∈ A} =
        wordMass p w * freshFillingState (children p w) A)

/-- Additional analytic assembly target, pp.174–175.
from: U10_5_kernel, U10_5_moment_transfer. -/
def SpineMomentConclusion : Prop := LogKernelContract K ∧
  (∀ᶠ p in atTop, ∀ j ≤ 2,
    Summable (fun q : ℕ+ => (K p q).toReal * |Real.log ((q : ℝ) / p) ^ j|))

/-- Additional measurable-event target for D10.8, p.177.
from: finite occurrence encoding, U10_8_parameters, L10_3. -/
def GoodEventMeasurable (E : SegmentExperiment) : Prop :=
  ∀ p e c P k N, e.Admissible E.xi → c.Admissible →
    MeasurableSet {x | BadTimeSuccess (E.geometry p x) e c
      (S18.scale E.quantiles P) (segmentBudget p) k N} ∧
    (∀ t, Measurable (fun x => firstWitness (E.geometry p x) e c
      (S18.scale E.quantiles P) (segmentBudget p) k N t)) ∧
    (∀ t j, MeasurableSet {x | GoodWitness (E.geometry p x) e c
      (S18.scale E.quantiles P) (segmentBudget p) k N t j})

/-- Countability is proved by a finite tree encoding, not assumed in any
measure definition. from: finite occurrence encoding, p.173. -/
def TreeCodeCountable : Prop := Countable RecursionTree

/-- Measurability obligations for all-vertex endpoint readouts, pp.177–180.
from: P8_5, finite first-success and occurrence selections. -/
def EndpointReadersMeasurable (R : (n : ℕ) → TrunkReader n) : Prop :=
  (∀ n, Measurable (R n).trunks) ∧
  (∀ n b ε K M, MeasurableSet (ApproximationEvent (R n) b ε K M)) ∧
  (∀ b n r ε, MeasurableSet (EndpointFailure b n r ε))

/-- One fixed exponent/buffer/failure tuple of P10.9, p.177.
from: P11_13, L10_4. -/
def BadTimeBound (E : SegmentExperiment) (e : Exponents) (c : Buffers) (B C : ℝ) : Prop :=
  ∃ A P₀ : ℝ, 0 < A ∧ 1 < P₀ ∧ ∃ N₀ : ℕ, ∀ P ≥ P₀,
    ∀ p k N, N₀ ≤ N → TestedRange e C P p k N →
    (E.realization p).law {x | ¬ BadTimeSuccess (E.geometry p x) e c
      (S18.scale E.quantiles P) (segmentBudget p) k N} ≤
        ENNReal.ofReal (A * Real.exp (-B * N))

end CriticalFK.S19
