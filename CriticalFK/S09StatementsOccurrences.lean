import CriticalFK.S09DefsOccurrences
import CriticalFK.S09StatementsSwitches

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.S09

/-- The exact incidence readout contract, provided by S08's actual assembly.
It contains only finite equalities/injections and the full fresh-filling
cylinder law. No asymptotic pinch or consistency estimate is an assumption. -/
def IncidenceReadout (b : S08.SideLengths) (r : OccurrenceReadout) : Prop :=
  (∀ i c, S08.beforeLengths b r.word i = some c →
    (r.frontier i).1 = c.perimeter ∧
    (∀ o q, o.Valid c.left c.right → q.Valid c.left c.right →
      (r.vertex i o = r.vertex i q ↔
        boundaryEqual (r.frontier i).2 (occurrenceOffset c o) (occurrenceOffset c q)))) ∧
  (∀ i c a o, S08.beforeLengths b r.word i = some c →
    r.word i = some a → o.Valid c.left c.right →
    (∀ q, nextOccurrence c a o = some q → r.vertex (i + 1) q = r.vertex i o) ∧
    (nextOccurrence c a o = none → ∀ j, i < j → ∀ q,
      ValidOccurrence b r j q → r.vertex j q ≠ r.vertex i o)) ∧
  (∀ i, (r.finiteRecord i).initial = b ∧
    (r.finiteRecord i).word = List.ofFn (fun j : Fin i =>
      (r.word j).getD (.face .left [])) ∧
    (r.finiteRecord i).payload i = some (r.frontier i)) ∧
  ∀ i c s j D, S08.beforeLengths b r.word i = some c →
    r.word i = some (.bridge s j) → (r.finiteRecord (i + 1)).payload i = some D →
    ∀ h k : ℕ, c.get s - j ≤ h → h ≤ c.get s →
      c.get s - j ≤ k → k ≤ c.get s →
      (r.vertex i ⟨s,h⟩ = r.vertex i ⟨s,k⟩ ↔
        boundaryEqual D.2 ((c.get s - h) % j) ((c.get s - k) % j))

def OccurrenceLaw {Ω D : Type} [MeasurableSpace Ω] [MeasurableSpace D]
    (Q : Measure Ω) (P : ℕ → ℝ) (b : ℕ → S08.SideLengths)
    (r : ℕ → Ω → OccurrenceReadout) (β : Ω → S07.Branch D) : Prop :=
  IsProbabilityMeasure Q ∧ (∀ n, 1 < P n) ∧ Tendsto P atTop atTop ∧
  (∀ n, Measurable (fun ω => (r n ω).word)) ∧
  (∀ n k, Measurable (fun ω => (r n ω).finiteRecord k)) ∧ Measurable β ∧
  (∀ n, Q.map (fun ω => (r n ω).word) = S08.peelingSequenceLaw (b n)) ∧
  (∀ n k,
    (Q.restrict {ω | (S08.beforeLengths (b n) (r n ω).word k).isSome}).map
      (fun ω => (r n ω).finiteRecord k) = S08.finiteExplorationLaw (b n) k) ∧
  ∀ᵐ ω ∂Q,
    (∀ n, IncidenceReadout (b n) (r n ω)) ∧ LabelInput (β ω) ∧
    S07.Polarity (S07.branchPath (β ω)) ∧
    S08.MarkedPreterminal P b (fun n => (r n ω).word) (S07.branchPath (β ω))

/-- All sequences on ONE good sample, not just deterministic or typical
vertices; every diverging subsequence remains a legal test. -/
def OccurrenceConsistency {D : Type} (b : ℕ → S08.SideLengths) (P : ℕ → ℝ)
    (r : ℕ → OccurrenceReadout) (β : S07.Branch D) : Prop :=
  ∀ k : ℕ → ℕ, StrictMono k → ∀ i j o q z w,
    Proposes (b ∘ k) (P ∘ k) (r ∘ k) β i o z →
    Proposes (b ∘ k) (P ∘ k) (r ∘ k) β j q w →
    (∀ᶠ n in atTop, (r (k n)).vertex (i n) (o n) =
      (r (k n)).vertex (j n) (q n)) → z = w

def TerminalConsistency {D : Type} (b : ℕ → S08.SideLengths) (P : ℕ → ℝ)
    (r : ℕ → OccurrenceReadout) (β : S07.Branch D) : Prop :=
  ∀ k : ℕ → ℕ, StrictMono k → ∀ i o z,
    Proposes (b ∘ k) (P ∘ k) (r ∘ k) β i o z →
    Persists (b ∘ k) (P ∘ k) (r ∘ k) β
      (fun n => (r (k n)).vertex (i n) (o n)) →
    z = β.parent.chart β.parent.target

/-- U5.14c, pp.77–78: persistence past every fixed surviving compact forces
the target, with no assertion about the discrete terminal absorption time.
from: L5_1, U5_14b, U5_B. -/
def U5_14c : Prop :=
  ∀ (Ω D : Type) [MeasurableSpace Ω] [MeasurableSpace D]
    (Q : Measure Ω) (P : ℕ → ℝ) (b : ℕ → S08.SideLengths)
    (r : ℕ → Ω → OccurrenceReadout) (β : Ω → S07.Branch D),
    OccurrenceLaw Q P b r β →
    ∀ k : ℕ → ℕ, StrictMono k → ∃ s : ℕ → ℕ, StrictMono s ∧
      ∀ᵐ ω ∂Q, TerminalConsistency (b ∘ k ∘ s) (P ∘ k ∘ s)
        (fun n => r (k (s n)) ω) (β ω)

/-- L5.14 spatial part, pp.76–78: shared vertices have one limiting
position, simultaneously over all arbitrary incidence sequences and times.
General exact readouts are used because S08's Assembly interface does not
yet define a canonical global vertex reader. No second peeling is defined.
from: U5_12b, D5_B, U5_B, U5_14a, U5_14b, L5_10, L5_5. -/
def L5_14_spatial : Prop :=
  ∀ (Ω D : Type) [MeasurableSpace Ω] [MeasurableSpace D]
    (Q : Measure Ω) (P : ℕ → ℝ) (b : ℕ → S08.SideLengths)
    (r : ℕ → Ω → OccurrenceReadout) (β : Ω → S07.Branch D),
    OccurrenceLaw Q P b r β →
    ∀ k : ℕ → ℕ, StrictMono k → ∃ s : ℕ → ℕ, StrictMono s ∧
      ∀ᵐ ω ∂Q, OccurrenceConsistency (b ∘ k ∘ s) (P ∘ k ∘ s)
        (fun n => r (k (s n)) ω) (β ω)

/-- L5.14, pp.76–78. Each clause allows further subsequences; stability of
the all-subsequence predicates gives a common refinement.
from: L5_14_spatial, U5_14c. -/
def L5_14 : Prop := L5_14_spatial ∧ U5_14c

end CriticalFK.S09
