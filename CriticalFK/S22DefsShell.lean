import CriticalFK.S22DefsEquality
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-! Shell integrals, pp. 206–209. Time/scale functions are parameters owned by
S21. A shell is a deterministic set of increment indices. `shellIntegral` is a
nonnegative sum, so is total even before the raw law is proved normalized. -/
noncomputable section
open scoped BigOperators ENNReal NNReal Classical
open MeasureTheory
namespace CriticalFK.S22

/-- Integer states in the closed window. Forward tests truncate at zero. -/
def testWindow (s r : ℝ) (forward : Bool := false) : Finset ℤ :=
  (Finset.Icc ⌈s - r⌉ ⌊s + r⌋).filter fun q => !forward || 0 ≤ q

/-- E11.15: the core radius is four times the next level radius. -/
def innerCore (s rNext : ℝ) (forward : Bool := false) : Finset ℤ :=
  testWindow s (4 * rNext) forward

/-- Move indices in the window, with the closed inner core removed. -/
def shellSlots (s r rNext : ℝ) (forward : Bool := false) : Finset ℤ :=
  testWindow s r forward \ innerCore s rNext forward

/-- A coordinate word read outwards in one direction. Its side allocation is
part of the argument, never conditioned on an equality or shell event. -/
def shellCoordinate {n : ℕ} (w : Fin n → Fin 2 × ℤ) (a : Fin 2) (sign : ℤ) :
    Fin n → ℤ := fun t => if (w t).1 = a then sign * (w t).2 else 0

/-- Necessary survival, relative to the inner endpoint, at every state. -/
def slotSurvives {n : ℕ} (w : Fin n → Fin 2 × ℤ) (a : Fin 2)
    (sign : ℤ) (allowance : ℝ) : Prop :=
  ∀ t ≤ n, -allowance ≤ (F10.partialSum (shellCoordinate w a sign) t : ℝ)

/-- Sum of full coordinate oscillations over both time directions. -/
def shellOscillation (n : Fin 2 → ℕ)
    (w : (d : Fin 2) → Fin (n d) → Fin 2 × ℤ) : ℝ :=
  ∑ d, ∑ a : Fin 2, F10.oscillation (shellCoordinate (w d) a 1)

/-- Integration over independent fair-side raw words. This is an integral
functional, not a second definition of S08's raw walk or its law. -/
def shellIntegral {ι : Type*} [Fintype ι] (n : ι → ℕ)
    (F : ((i : ι) → Fin (n i) → Fin 2 × ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' w, (∏ i, ∏ t, ((1 / 2 : ℝ≥0∞) * F10.rawWeight (w i t).2)) * F w

/-- One weight, not one power for each ancestor of a nested window. -/
def momentWeight (θ D P : ℝ) : ℝ≥0∞ := ENNReal.ofReal (1 + (D / P) ^ θ)

/-- Distinct bit labels are a finset of (direction, coordinate). -/
def shellMoment (n : Fin 2 → ℕ) (bits : Finset (Fin 2 × Fin 2))
    (sign : Fin 2 → ℤ) (θ D P allowance : ℝ) : ℝ≥0∞ :=
  shellIntegral n fun w =>
    if ∀ b ∈ bits, slotSurvives (w b.1) b.2 (sign b.1) allowance
    then momentWeight θ (D + shellOscillation n w) P else 0

/-- Real supremum, total via sSup. Boundedness and measurability are separate
obligations in E11.17, not assumptions smuggled into a process definition. -/
def pathSupremum (x : ℝ≥0 → ℝ) (T : ℝ≥0) : ℝ := sSup (x '' Set.Icc 0 T)

def pathMaximum (x : ℝ≥0 → ℝ) (T : ℝ≥0) : ℝ :=
  sSup ((fun t => |x t|) '' Set.Icc 0 T)

def pathSurvives (x : ℝ≥0 → ℝ) (T : ℝ≥0) (u : ℝ) : Prop :=
  ∀ t ∈ Set.Icc 0 T, -u ≤ x t

/-- Position majorant from fixed occupied neighborhoods. Empty maximum = 1. -/
def positionMajorant (R θ : ℝ) (levels : Finset ℕ) (U : ℕ → Finset ℤ)
    (i : ℕ) (q : ℤ) : ℝ :=
  sSup ({1} ∪ ((fun j =>
    if i < j ∧ q ∈ U j then R ^ (θ * (j - i : ℕ)) else 1) '' (levels : Set ℕ)))

example {n : ℕ} (w : Fin n → Fin 2 × ℤ) (a : Fin 2) :
    shellCoordinate w a 0 = 0 := by funext t; simp [shellCoordinate]
example (w : Fin 0 → Fin 2 × ℤ) (a : Fin 2) (sign : ℤ) (u : ℝ) (hu : 0 ≤ u) :
    slotSurvives w a sign u := by
  intro t ht
  simpa [F10.partialSum] using neg_nonpos.mpr hu
example : innerCore 0 1 = testWindow 0 4 := by norm_num [innerCore]
example (s r : ℝ) (f : Bool) : shellSlots s r (r / 4) f = ∅ := by
  simp [shellSlots, innerCore, show 4 * (r / 4) = r by ring]
example (θ P : ℝ) (hθ : θ ≠ 0) : momentWeight θ 0 P = 1 := by
  simp [momentWeight, Real.zero_rpow hθ]
example : pathSurvives (fun _ => 0) 1 0 := by intro t ht; simp
example (R θ : ℝ) (U : ℕ → Finset ℤ) (i : ℕ) (q : ℤ) :
    positionMajorant R θ ∅ U i q = 1 := by
  simp [positionMajorant]

end CriticalFK.S22
