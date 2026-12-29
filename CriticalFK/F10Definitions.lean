import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Choose.Basic

/-!
The exact one-coordinate weights of (5.1), with the fair side choice removed.
The normalized disk coefficients are defined by the least nonnegative solution
of (3.3). Finite-depth iteration expands the bridge/ring decomposition; the
critical constants `c_*² = 8` and `c_* X = 1/2` have already been substituted.
No tail estimate, normalization, or probabilistic conclusion is built into a
structure or assumed here. All sample spaces below are countable discrete spaces.
-/
noncomputable section
open scoped ENNReal BigOperators
namespace CriticalFK.F10

/-- One expansion of the critical normalized disk recursion (3.3). -/
def diskStep (f : ℕ → ℝ≥0∞) (p : ℕ) : ℝ≥0∞ :=
  if p = 0 then 1 else
    (1 / 8) * (∑ i ∈ Finset.range (p - 1), f i * f (p - 2 - i)) +
    (1 / 4) * ∑' k : ℕ, ∑' l : ℕ,
      (Nat.choose (k + l) l : ℝ≥0∞) * (1 / 2) ^ (k + l + 1) *
        f l * f (p + k - 1)

/-- Disk weights with a bound on the depth of the peeling decomposition. -/
def diskApprox : ℕ → ℕ → ℝ≥0∞
  | 0, p => if p = 0 then 1 else 0
  | n + 1, p => diskStep (diskApprox n) p

/-- `f_p = c_*^{-p} F_p(X)` from §3.3, as a nonnegative generating series. -/
def diskCoeff (p : ℕ) : ℝ≥0∞ := ⨆ n, diskApprox n p

/-- The thinned law: twice the per-side weight `w_z` in (5.1). -/
def rawWeight (z : ℤ) : ℝ≥0∞ :=
  if z ≤ -2 then (1 / 4) * diskCoeff (-z - 2).toNat else
    (1 / 4) * ∑' l : ℕ,
      (Nat.choose ((z + 1).toNat + l) l : ℝ≥0∞) *
        (1 / 2) ^ ((z + 1).toNat + l + 1) * diskCoeff l

/-- Discrete product weight. This definition needs no measurability assumptions. -/
def wordWeight (q : ℤ → ℝ≥0∞) {n : ℕ} (v : Fin n → ℤ) : ℝ≥0∞ :=
  ∏ i, q (v i)

/-- Mass of an event in an `n`-step word. -/
def wordMass (q : ℤ → ℝ≥0∞) (n : ℕ) (E : (Fin n → ℤ) → Prop) : ℝ≥0∞ := by
  classical
  exact ∑' v : Fin n → ℤ, if E v then wordWeight q v else 0

/-- Position after `t` steps; only `t ≤ n` is used below. -/
def partialSum {n : ℕ} (v : Fin n → ℤ) (t : ℕ) : ℤ :=
  ∑ i : Fin n, if i.val < t then v i else 0

/-- A strict descending record, with depth in the closed target interval. -/
def recordIn {n : ℕ} (v : Fin n → ℤ) (x w : ℝ) : Prop :=
  ∃ t : ℕ, 0 < t ∧ t ≤ n ∧
    (∀ u : ℕ, u < t → partialSum v t < partialSum v u) ∧
    x - w ≤ -(partialSum v t : ℝ) ∧ -(partialSum v t : ℝ) ≤ x + w

/-- All prescribed depths are reached by descending records in this word. -/
def recordsIn {m n : ℕ} (v : Fin n → ℤ) (x w : Fin m → ℝ) : Prop :=
  ∀ i, recordIn v (x i) (w i)

/-- Finite-horizon supremum gives the infinite-word record event. -/
def recordMass (x w : ℝ) : ℝ≥0∞ :=
  ⨆ n, wordMass rawWeight n (fun v => recordIn v x w)

def recordsMass {m : ℕ} (x w : Fin m → ℝ) : ℝ≥0∞ :=
  ⨆ n, wordMass rawWeight n (fun v => recordsIn v x w)

/-- Depth gaps, with the first gap measured from zero. -/
def depthGap {m : ℕ} (x : Fin m → ℝ) (i : Fin m) : ℝ :=
  x i - if h : 0 < i.val then x ⟨i.val - 1, by omega⟩ else 0

/-- A concrete version of the two-neighbor width separation in Lemma 11.6. -/
def SeparatedDepths {m : ℕ} (x w : Fin m → ℝ) : Prop :=
  (∀ i, 4 * w i ≤ depthGap x i) ∧
  (∀ (i : Fin m) (h : 0 < i.val),
    4 * w ⟨i.val - 1, by omega⟩ ≤ depthGap x i)

/-- Full oscillation (maximum minus minimum), including the initial value zero. -/
def oscillation {n : ℕ} (v : Fin n → ℤ) : ℝ :=
  ((Finset.range (n + 1)).sup fun t =>
    (Finset.range (n + 1)).sup fun u => (partialSum v t - partialSum v u).natAbs : ℕ)

/-- The scale of a chunk of `s` unthinned time steps in §11.4. -/
def chunkScale (s : ℕ) : ℝ := (2 / Real.pi ^ 2) * (s : ℝ) * Real.log s

/-- Upper dyadic bins: bin 0 includes zero; bin `k+1` is `(2^k a, 2^(k+1) a]`. -/
def InRangeBin (a r : ℝ) (k : ℕ) : Prop :=
  r ≤ (2 : ℝ) ^ k * a ∧ (k = 0 ∨ (2 : ℝ) ^ k * a / 2 < r)

/-- A specified displacement and range bin of one thinned coordinate. -/
def chunkMass (s n : ℕ) (y : ℤ) (k : ℕ) : ℝ≥0∞ :=
  wordMass rawWeight n fun v =>
    partialSum v n = y ∧ InRangeBin (chunkScale s) (oscillation v) k

/-- Joint mass of all displacement columns, after fixing allocation counts.
Two columns belonging to the same chunk use the same `s`; their counts add to
`s`. Allowing all counts in `[s/4,3s/4]` is the stronger independent-column form. -/
def columnsMass {d : ℕ} (s n : Fin d → ℕ) (y : Fin d → ℤ) (k : Fin d → ℕ) : ℝ≥0∞ := by
  classical
  exact ∑' v : (i : Fin d) → Fin (n i) → ℤ,
    if ∀ i, partialSum (v i) (n i) = y i ∧
      InRangeBin (chunkScale (s i)) (oscillation (v i)) (k i)
    then ∏ i, wordWeight rawWeight (v i) else 0

/-- Exact fair binomial mass of a side count outside `[s/4,3s/4]`. -/
def atypicalAllocationMass (s : ℕ) : ℝ≥0∞ :=
  ∑ j ∈ Finset.range (s + 1),
    if 4 * j < s ∨ 3 * s < 4 * j then
      (Nat.choose s j : ℝ≥0∞) * (1 / 2) ^ s else 0

/-- Barrier used in the proof of Lemma 11.6, killed below zero. -/
def recordBarrier (lambda : ℝ) (s : ℤ) : ℝ≥0∞ :=
  if 0 ≤ s then ENNReal.ofReal ((1 + (s : ℝ)) ^ (-lambda)) else 0

end CriticalFK.F10
