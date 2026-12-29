import CriticalFK.P1661Repair
import CriticalFK.P1193Defs

/-! P1663: sizes of the nodes of a query. A query of a disk is compared with entries which have an INDEPENDENT list of labels
(`slotMode`, `slotsLaw`); one step of such an entry is `P1193.FiniteBranch`, which holds for every fixed list, and the detached disks
are again entries with lists of the same kind. Definitions only. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1663
open I01

/-! ### What is read from a tree in units of 2 (the clock of `sidesPath` needs a unit above 1) -/

/-- Side sum + 2 of a path in the unit 2, at time `t`. -/
def total (p : S12.SidePath) (t : ℝ≥0) : ℝ := 2 * (p t 0 + p t 1) + 2

/-- In the end the first path is below the initial perimeter of the second one (by more than 2). -/
def Shut (p q : S12.SidePath) : Prop := ∃ N : ℕ, ∀ n : ℕ, N ≤ n → total p n + 2 < total q 0

/-- Paths of a tree, with the information which nodes are there. -/
def paths (t : S12.PrimaryInput) : S12.Address → Option S12.SidePath := fun a =>
  match t a with
  | .inl _ => none
  | .inr v => some (P967.nodePath (.inr v))

/-- The root has perimeter `k`; the node `a` is there, its perimeter is between `ρ k` and `k / ρ` and none of its sides is
short; no node on the way to `a` is a last survivor. -/
def Sound (ρ : ℝ) (k : ℕ) (T : S12.Address → Option S12.SidePath) (a : S12.Address) : Prop :=
  (∃ p, T [] = some p ∧ total p 0 = k) ∧
  (∃ p, T a = some p ∧ ρ * k ≤ total p 0 ∧ ρ * total p 0 ≤ k ∧ ∀ s : Fin 2, ρ * total p 0 ≤ 2 * p 0 s + 1) ∧
  ∀ b i, b ++ [i] <+: a → ∃ p q, T b = some p ∧ T (b ++ [i]) = some q ∧ Shut p q

/-! ### Entries with a list of slots -/

/-- An inherited entry in a disk of perimeter `k` with the target list `σ` (slots counted from the source; `k` or more: the label
is outside). -/
def slotMode (k : ℕ) (σ : ℕ → ℕ) : EntryMode :=
  (false, (false, false), fun j => .inr (if σ j < k then (σ j : ℝ) / k else 1),
    fun j => .inr (if min (σ j.unpair.1) k ≤ min (σ j.unpair.2) k then 0 else 1))

/-- An independent list. -/
def slotsLaw (κ : Measure ℕ) : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ => κ

/-- Relative slots of the possible targets of the query tree number `q` in a disk of perimeter `k`: all of them for a birth,
and the windows of the query, counted from its source. -/
def aims (k : ℕ) : ℕ → Set ℕ
  | 0 => Iio k
  | j+1 => {t | t < k ∧ (diskEntryQuery j).Asks ((((t + ((cyclicSlot k (diskEntryQuery j).1).map Fin.val).getD 0) % k : ℕ) : ℝ) / k)}

/-- Law of the paths of an entry with an independent list, uniform on the slots `E`. -/
def entryPaths (k : ℕ) (E : Set ℕ) (B : Set (S12.Address → Option S12.SidePath)) : ℝ≥0∞ :=
  ((slotsLaw (ProbabilityTheory.uniformOn E)).prod (S48.fanLaw k)) {z |
    paths (P564.entryTree 2 z.2.1 z.2.2 (slotMode k z.1)) ∈ B}

/-- **A query is an entry with a uniform list.** Also a fresh entry is. -/
def QueryIsEntry : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ B : Set (S12.Address → Option S12.SidePath), MeasurableSet {t | paths t ∈ B} →
    (∀ q : ℕ, (∃ t ∈ aims k q, 0 < t) →
      S48.fanLaw k {x | paths (P967.diskTree x.1 x.2 2 (pairAreaUnit 2) q) ∈ B} ≤ entryPaths k (aims k q) B) ∧
    ∀ m : EntryMode, m.1 = true →
      S48.fanLaw k {x | paths (P564.entryTree 2 x.1 x.2 m) ∈ B} ≤ entryPaths k (Iio k) B

/-! ### One step from a fixed split -/

/-- Two intervals of slots `[A 0, B 0)`, `[A 1, B 1)`. -/
def arcs (A B : Fin 2 → ℕ) : Set ℕ := {t | ∃ i, A i ≤ t ∧ t < B i}

/-- Each of the two intervals is empty or has at least the part `ρ` of the perimeter `k`; not both are empty. -/
def Wide (ρ : ℝ) (k : ℕ) (E : Set ℕ) : Prop :=
  ∃ A B : Fin 2 → ℕ, E = arcs A B ∧ (∀ i, B i ≤ k ∧ (B i ≤ A i ∨ ρ * k ≤ (B i : ℝ) - A i)) ∧ ∃ i, A i < B i

/-- Slots of the detached disk `e` which come from the slots `E` of the root. -/
def kept (q : P1193.Word) (e : ℕ) (E : Set ℕ) : Set ℕ := {s' | ∃ s ∈ E, P1193.childSpot q e s = some s'}

/-- The word is admissible, the detached disk of rank `i` is there, it is larger than the last survivor (by more than 2), its perimeter is comparable with `k`, and it has no slot
of `E` or a wide set of them. -/
def Fine (ρ : ℝ) (k : ℕ) (E : Set ℕ) (i : ℕ) (q : P1193.Word) : Prop :=
  let e := P909.pick q i
  (S08.runLengths q.1 q.2).isSome ∧ i < q.2.length ∧ P1193.survivor q + 2 < P909.sizeAt q e ∧ ρ * k ≤ P909.sizeAt q e ∧ ρ * P909.sizeAt q e ≤ k ∧
    (kept q e E = ∅ ∨ Wide ρ (P909.sizeAt q e) (kept q e E))

/-- **One step**, uniformly over all splits which are not pinched and all pairs of long intervals (or empty ones) whose ends are not
close to the target. -/
def StepEstimate : Prop :=
  ∀ (i : ℕ) (ρ : ℝ) (η : ℝ≥0∞), 0 < ρ → 0 < η → ∃ ρ' : ℝ, 0 < ρ' ∧ ∃ K : ℕ, ∀ b : S08.SideLengths, K ≤ b.perimeter →
    (∀ s, ρ * b.perimeter ≤ b.get s) → ∀ A B : Fin 2 → ℕ,
    (∀ i, B i ≤ b.perimeter ∧ (B i ≤ A i ∨ ρ * b.perimeter ≤ (B i : ℝ) - A i ∧
      ρ * b.perimeter ≤ |(A i : ℝ) - (b.left + 1)| ∧ ρ * b.perimeter ≤ |(B i : ℝ) - (b.left + 1)|)) →
    S08.peelingSequenceLaw b {s | ¬ Fine ρ' b.perimeter (arcs A B) i (b, S48.stopWord s)} ≤ η

/-! ### Several windows -/

/-- A union of `n` sets, each empty or wide. -/
def Broad (ρ : ℝ) (k : ℕ) : ℕ → Set ℕ → Prop
  | 0, E => E = ∅
  | n+1, E => ∃ F G, E = F ∪ G ∧ (F = ∅ ∨ Wide ρ k F) ∧ Broad ρ k n G

/-- `Fine` for the slots of several windows. -/
def FineN (n : ℕ) (ρ : ℝ) (k : ℕ) (E : Set ℕ) (i : ℕ) (q : P1193.Word) : Prop :=
  let e := P909.pick q i
  (S08.runLengths q.1 q.2).isSome ∧ i < q.2.length ∧ P1193.survivor q + 2 < P909.sizeAt q e ∧ ρ * k ≤ P909.sizeAt q e ∧ ρ * P909.sizeAt q e ≤ k ∧
    Broad ρ (P909.sizeAt q e) n (kept q e E)

/-- A union of `n` pairs of long intervals (or empty ones) whose ends are not close to the target `t`. -/
def Ends (ρ : ℝ) (k t : ℕ) : ℕ → Set ℕ → Prop
  | 0, E => E = ∅
  | n+1, E => ∃ (A B : Fin 2 → ℕ) (G : Set ℕ), E = arcs A B ∪ G ∧
      (∀ i, B i ≤ k ∧ (B i ≤ A i ∨ ρ * k ≤ (B i : ℝ) - A i ∧ ρ * k ≤ |(A i : ℝ) - t| ∧ ρ * k ≤ |(B i : ℝ) - t|)) ∧ Ends ρ k t n G

end CriticalFK.P1663
