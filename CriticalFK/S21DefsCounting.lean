import CriticalFK.S21DefsWitness
import Mathlib.Probability.Kernel.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Data.Finset.Powerset

noncomputable section
open scoped BigOperators ENNReal Topology Classical
open MeasureTheory ProbabilityTheory Filter
namespace CriticalFK.S21

def representativeLeaves {n : ℕ} (F : Leaves n) (replace : Fin n → Bool)
    (X : ℤ → Fin 2 → ℤ) (s : Scales) (U : ℝ) : Leaves n where
  depth := F.depth
  time e := if replace e then
    representative X (max 0 ⌈U + gridBox (s.r (F.depth e)) U (F.time e) *
      s.r (F.depth e)⌉) (F.time e) (s.P (F.depth e)) else F.time e

def gridExcess {n : ℕ} (F : Leaves n) (s : Scales) (U : ℝ) : ℝ :=
  s.g * ∑ j ∈ Finset.range (s.J + 1),
    ((F.m s U j : ℝ) - (F.nodes (s.r j) j).card)

def entropyRemainder (C : ℝ) (D n A B S : ℕ) : ℝ :=
  C * D * n * Real.log (1 + (S : ℝ) / n) +
    n * (Real.log A + Real.log B + C * D)

/-- Count integer bin vectors, including the unique empty vector. -/
def binCount (m budget : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun v : Fin m → Fin (budget + 1) =>
    (∑ e, (v e).val) ≤ budget).card

def SharingPartition {m : ℕ} (p : Finset (Finset (Fin m))) : Prop :=
  (∀ a ∈ p, a.Nonempty) ∧
  (∀ e : Fin m, ∃! a, a ∈ p ∧ e ∈ a)
def groupSpan {m : ℕ} (depth : Fin m → ℕ) (a : Finset (Fin m)) : ℕ :=
  if h : a.Nonempty then a.sup depth - (a.image depth).min' (h.image depth) else 0
def sharingWeight {m : ℕ} (depth : Fin m → ℕ) (c g : ℝ)
    (p : Finset (Finset (Fin m))) : ℝ :=
  ∏ a ∈ p, Real.exp (-c * g * groupSpan depth a)
def sharingSum {m : ℕ} (depth : Fin m → ℕ) (c g : ℝ) : ℝ := by
  classical
  exact ∑ p ∈ (Finset.univ : Finset (Fin m)).powerset.powerset,
    if SharingPartition p then sharingWeight depth c g p else 0

/-- A finite ordinary iid integral. This is an integration functional using
F10's law, not another definition of the raw law. -/
def rawIntegral (n : ℕ) (F : (Fin n → Fin 2 × ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' w, (∏ i, (1 / 2 : ℝ≥0∞) * F10.rawWeight (w i).2) * F w
def wordPath {n : ℕ} (w : Fin n → Fin 2 × ℤ) (t : ℤ) (c : Fin 2) : ℤ :=
  F10.partialSum (fun i => if (w i).1 = c then (w i).2 else 0) t.toNat

structure ErasureLayout (m : ℕ) where
  first : Fin m → ℤ
  last : Fin m → ℤ
  depth : Fin m → ℕ

def ErasureLayout.totalBins {m n : ℕ} (E : ErasureLayout m) (s : Scales)
    (w : Fin n → Fin 2 × ℤ) : ℕ :=
  ∑ e, erasureBin (erasureSize (wordPath w) (E.first e) (E.last e) (s.P (E.depth e)))
def ErasureLayout.gridCompatible {m : ℕ} (E : ErasureLayout m)
    (s : Scales) (U : ℝ) (n : ℕ) : Prop :=
  ∀ e, E.depth e ≤ s.J ∧ 0 ≤ E.first e ∧ E.first e ≤ E.last e ∧
    E.last e ≤ n ∧ ∃ k : ℤ,
      E.first e = max 0 ⌈U + k * s.r (E.depth e)⌉ ∧
      E.last e = min (n : ℤ) (⌈U + (k + 1) * s.r (E.depth e)⌉ - 1)

/-- Generic fixed forced-coordinate integral. Values at forced coordinates
are held fixed and their ordinary masses are kept outside the residual integral. -/
def forcedIntegral {n : ℕ} (I : Finset (Fin n)) (z : Fin n → Fin 2 × ℤ)
    (F : (Fin n → Fin 2 × ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' w : {i : Fin n // i ∉ I} → Fin 2 × ℤ,
    (∏ i, (1 / 2 : ℝ≥0∞) * F10.rawWeight (w i).2) *
      F (fun i => if h : i ∈ I then z i else w ⟨i, h⟩)

/-- Forward-origin tests only: no equality chunks or forced coordinates. -/
def forwardOriginMass (s : Scales) (levels : Finset ℕ)
    (bits : ℕ → Bit) (singular : ℕ → Bool) (C c : ℝ) (n : ℕ) : ℝ≥0∞ :=
  rawIntegral n fun w => if ∀ j ∈ levels,
    if singular j then Singularity (wordPath w) 0 (s.r (j + 1)) (c * s.P j) true
    else (bits j).forward = true ∧ PositiveBit (wordPath w) 0 (bits j)
      (s.r (j + 1)) (2 * s.r j) (C * s.P (j + 1)) then 1 else 0

/-- Backwards integration on an arbitrary measurable history space. All
placement indicators remain in E, and the next history may depend on the output. -/
def scheduleMass {H : Type*} [MeasurableSpace H] (K : ℕ → Kernel H H)
    (E : ℕ → H → H → Prop) : ℕ → ℕ → H → ℝ≥0∞
  | _, 0, _ => 1
  | start, len + 1, h => ∫⁻ h',
      if E start h h' then scheduleMass K E (start + 1) len h' else 0 ∂ K start h

def barrier (lambda x : ℝ) : ℝ := if 0 ≤ x then (1 + x) ^ (-lambda) else 0
def cauchyIntegrand (lambda t : ℝ) : ℝ :=
  ((if 0 < 1 + t then (1 + t) ^ (-lambda) else 0) - 1) / t ^ 2
def positiveIntegrand (lambda z : ℝ) : ℝ :=
  (z ^ (-lambda) + z ^ lambda - 2) / (1 - z) ^ 2
def cauchyPV (lambda : ℝ) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) fun ε =>
    ∫ t in {t : ℝ | ε ≤ |t|}, cauchyIntegrand lambda t
def generatorIncrement (lambda s : ℝ) : ℝ :=
  ∑' z : ℤ, (F10.rawWeight z).toReal * barrier lambda (s + z)

example (s : Scales) (U : ℝ) : gridExcess emptyLeaves s U = 0 := by
  simp [gridExcess, Leaves.m, Leaves.boxes, Leaves.active]
example (lambda g : ℝ) : sharingWeight (Fin.elim0 : Fin 0 → ℕ) lambda g ∅ = 1 := by
  simp [sharingWeight]
example {H : Type*} [MeasurableSpace H] (K : ℕ → Kernel H H)
    (E : ℕ → H → H → Prop) (i : ℕ) (h : H) : scheduleMass K E i 0 h = 1 := rfl
example (lambda : ℝ) : barrier lambda (-1) = 0 := by norm_num [barrier]

end CriticalFK.S21
