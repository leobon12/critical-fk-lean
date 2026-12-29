import CriticalFK.S12DefsPrimary
import CriticalFK.ST1Geometry
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! Buffered numerical observations, p.110. A witness is an actual raw primal
path or polyhedral curve (supplied as a parameter), never a path on a limiting
boundary quotient. Costs use ENNReal, so empty infima are infinity. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace CriticalFK.S12

structure BufferedTest (X : Type*) where
  ports : ℕ
  port : Fin ports → Set X
  confinement : Set X
  /-- Ordered subpath requirements, indexed by their two visited ports. -/
  subpaths : List (Fin ports × Fin ports × Set X)
  /-- Winding passages, p.110: the path is closed and separates the two regions. Only read by `Reads`. -/
  loops : List (Set X × Set X) := []

/-- The ports, the confinement and the marked subpaths; this is all that extremal lengths and joint budgets read. -/
def BufferedTest.Accepts {X : Type*} (t : BufferedTest X) (p : ℝ → X) : Prop :=
  ∃ visit : Fin t.ports → ℝ, StrictMono visit ∧
    (∀ i, visit i ∈ Icc 0 1 ∧ p (visit i) ∈ t.port i) ∧
    p '' Icc 0 1 ⊆ t.confinement ∧
    ∀ q ∈ t.subpaths, q.1 ≤ q.2.1 ∧
      p '' Icc (visit q.1) (visit q.2.1) ⊆ q.2.2

/-- The path is closed, and its trace separates a point of A from a point of B: it meets every curve between them
(as in `S17.Surrounds`). Larger regions make this weaker, like every other clause of a test. -/
def Encloses {X : Type*} [TopologicalSpace X] (p : ℝ → X) (A B : Set X) : Prop :=
  p 0 = p 1 ∧ ∃ a ∈ A, ∃ b ∈ B, ∀ c : C(unitInterval, X), c 0 = a → c 1 = b → ∃ s, c s ∈ p '' Icc 0 1

/-- A walk is read by the test: it is accepted, and it is a winding passage for every pair in `loops`. -/
def BufferedTest.Reads {X : Type*} [TopologicalSpace X] (t : BufferedTest X) (p : ℝ → X) : Prop :=
  t.Accepts p ∧ ∀ q ∈ t.loops, Encloses p q.1 q.2

def passageCost {X W : Type*} (path : W → ℝ → X) (cost : W → ℝ≥0∞)
    (t : BufferedTest X) : ℝ≥0∞ :=
  ⨅ w : {w : W // t.Accepts (path w)}, cost w.val

/-- At once covers every lift of each full flag. No representative vertex or
degree bound is substituted for all-occurrence coverage. -/
structure PieceCover (n : ℕ+) (X : Type*) where
  count : ℕ
  flags : Fin count → Set (ST1.Flag n)
  upper : Fin count → Set X

def PieceCover.AllLifts {n X} (c : PieceCover n X)
    (image : ST1.Flag n → ST1.Triangle → Set X) : Prop :=
  (∀ f, ∃ i, f ∈ c.flags i) ∧
  ∀ i f, f ∈ c.flags i → ∀ p, image f p ⊆ c.upper i

def PieceCover.MeshBelow {n X} [PseudoMetricSpace X] (c : PieceCover n X)
    (ε : ℝ) : Prop := ∀ i, ∀ x ∈ c.upper i, ∀ y ∈ c.upper i, dist x y < ε

def PieceCover.StarComplete {n X} (c : PieceCover n X)
    (star : ST1.Flag n → Set (ST1.Flag n)) (protectedFlags : Set (ST1.Flag n))
    (buffer : Set X) : Prop :=
  ∀ f ∈ protectedFlags, ∀ g ∈ star f, ∃ i, g ∈ c.flags i ∧ c.upper i ⊆ buffer

structure PrivateBuffers (B : ℕ) (X : Type*) where
  inner : Fin B → Set X
  protection : Fin B → Set X
  buffer : Fin B → Set X

def PrivateBuffers.Separated {B X} [TopologicalSpace X]
    (b : PrivateBuffers B X) : Prop :=
  (∀ i, IsCompact (b.inner i) ∧ IsCompact (b.protection i) ∧
    IsOpen (b.buffer i) ∧ b.inner i ⊆ interior (b.protection i) ∧
    b.protection i ⊆ b.buffer i) ∧
  ∀ i j, i ≠ j → Disjoint (b.buffer i) (b.buffer j)

/-- Countable alphabets, deterministic cost units and positive margins.
`test q k` is the kth spatial refinement of the qth port/confinement test. -/
structure ObservationArray (W : ℕ → Type*) where
  test : (n : ℕ) → ℕ → ℕ → Set (W n)
  cost : (n : ℕ) → ℕ → W n → ℝ≥0∞

def ObservationArray.value {W} (a : ObservationArray W) (n q k : ℕ) : ℝ≥0∞ :=
  ⨅ w : a.test n q k, a.cost n q w.val

/-- Both subsequential envelopes are kept. Equality of the two is not assumed. -/
def ObservationArray.lowerProfile {W} (a : ObservationArray W) (q : ℕ) : ℝ≥0∞ :=
  ⨆ k, Filter.liminf (fun n => a.value n q k) atTop

def ObservationArray.upperProfile {W} (a : ObservationArray W) (q : ℕ) : ℝ≥0∞ :=
  ⨆ k, Filter.limsup (fun n => a.value n q k) atTop

/-- An equivalent positive-margin exhaustion on the same raw witnesses.
These are curve-family inclusions, also suitable for variational functionals. -/
def CofinalArrays {W} (a b : ObservationArray W) : Prop :=
  a.cost = b.cost ∧
  (∀ q k, ∃ l, ∀ᶠ n in atTop, b.test n q l ⊆ a.test n q k) ∧
  (∀ q k, ∃ l, ∀ᶠ n in atTop, a.test n q l ⊆ b.test n q k)

def SameProfiles {W} (a b : ObservationArray W) : Prop :=
  a.lowerProfile = b.lowerProfile ∧ a.upperProfile = b.upperProfile

/-- Strict budget queries determine the numerical cost without deciding
attainment at equality. All rational budgets and slacks are recorded. -/
def budgetReadout (x : ℝ≥0∞) (c ε : ℚ) : Prop :=
  0 < ε ∧ x < ENNReal.ofReal ((c - ε : ℚ) : ℝ)

example {X : Type*} (t : BufferedTest X) (p : Empty → ℝ → X)
    (c : Empty → ℝ≥0∞) : passageCost p c t = ⊤ := by simp [passageCost]
example {W} (a : ObservationArray W) : CofinalArrays a a :=
  ⟨rfl, fun _ k => ⟨k, Filter.Eventually.of_forall (fun _ => Set.Subset.rfl)⟩,
    fun _ k => ⟨k, Filter.Eventually.of_forall (fun _ => Set.Subset.rfl)⟩⟩
example (c ε : ℚ) : ¬ budgetReadout ⊤ c ε := by simp [budgetReadout]

end CriticalFK.S12
