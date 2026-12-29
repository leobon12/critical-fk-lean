import CriticalFK.S15DefsBudgets

/-! The explicit first-exit clock of p.146. Every operation is total. The
continuous/increasing/measurable assertions are separate statement obligations. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.S15

def timeClamp (t : ℝ) : Time :=
  ⟨max 0 (min 1 t), le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

def pathAt (γ : Curve ℂ) (t : ℝ) : ℂ := γ (timeClamp t)

/-- First CLOSED threshold after a, with terminal time 1 when no hit exists. -/
def firstExit (γ : Curve ℂ) (s a : ℝ) : ℝ :=
  if (∃ t ∈ Icc a 1, s ≤ dist (pathAt γ a) (pathAt γ t)) then
    sInf {t : ℝ | t ∈ Icc a 1 ∧ s ≤ dist (pathAt γ a) (pathAt γ t)} else 1

def greedyTime (γ : Curve ℂ) (s : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => if greedyTime γ s n < 1 then firstExit γ s (greedyTime γ s n) else 1

/-- Finite termination follows from uniform continuity at each positive scale.
The no-termination branch is zero and is never used in the intended setting. -/
def terminalExit (γ : Curve ℂ) (s : ℝ) : ℕ :=
  if h : ∃ n, greedyTime γ s n = 1 then Nat.find h else 0

def completeExits (γ : Curve ℂ) (s : ℝ) : Finset ℕ :=
  if 0 < s then (Finset.range (terminalExit γ s)).filter (fun j =>
    s ≤ dist (pathAt γ (greedyTime γ s j)) (pathAt γ (greedyTime γ s (j+1)))) else ∅

/-- Continuous uniform distribution of one unit of clock mass over [a,b]. -/
def intervalClock (a b t : ℝ) : ℝ := max 0 (min 1 ((t-a)/(b-a)))

def scaleClock (γ : Curve ℂ) (s t : ℝ) : ℝ :=
  ((completeExits γ s).card : ℝ)⁻¹ *
    ∑ j ∈ completeExits γ s, intervalClock (greedyTime γ s j) (greedyTime γ s (j+1)) t

/-- Base mass one, plus total dyadic mass at most one. A zero-count scale
contributes zero, including for a constant curve. -/
def unnormalizedClock (γ : Curve ℂ) (t : ℝ) : ℝ :=
  t + ∑' k : ℕ, (2 : ℝ)^(-((k+1 : ℕ) : ℤ)) * scaleClock γ ((2 : ℝ)^(-(k : ℤ))) t

def exitClock (γ : Curve ℂ) (t : ℝ) : ℝ :=
  if 0 < unnormalizedClock γ 1 then unnormalizedClock γ t / unnormalizedClock γ 1 else t

def inverseClock (γ : Curve ℂ) (u : ℝ) : ℝ :=
  sInf {t : ℝ | t ∈ Icc 0 1 ∧ u ≤ exitClock γ t}

def retimedPath (γ : Curve ℂ) : Curve ℂ :=
  if h : Continuous (fun u : Time => pathAt γ (inverseClock γ u)) then
    ⟨fun u => pathAt γ (inverseClock γ u), h⟩ else γ

example : timeClamp 0 = ⟨0, by norm_num⟩ := by ext; norm_num [timeClamp]
example (γ : Curve ℂ) : greedyTime γ 1 0 = 0 := rfl
example (γ : Curve ℂ) : completeExits γ 0 = ∅ := by simp [completeExits]
example (a b : ℝ) (h : a < b) : intervalClock a b a = 0 := by simp [intervalClock]
example (a b : ℝ) (h : a < b) : intervalClock a b b = 1 := by
  simp [intervalClock, ne_of_gt (sub_pos.mpr h)]
end CriticalFK.S15
