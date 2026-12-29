import CriticalFK.S22DefsShell
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! Address summation functionals, pp. 209–210. Codes, graphs, time nodes and
their selection rules remain S21 objects; these definitions take their counts
as arguments and do not manufacture a second code type. -/
noncomputable section
open MeasureTheory Filter
open scoped BigOperators ENNReal Topology Classical
namespace CriticalFK.S22

/-- Deterministic equality gain, keeping the positive part at each level. -/
def equalityGain {J : Type*} [Fintype J] (g : ℝ) (v c lost : J → ℕ) : ℝ :=
  g * ∑ j, ((v j - c j - lost j : ℕ) : ℝ)

/-- One gain per distinct directed bit and one per singularity. -/
def shellGain (g lambda θ : ℝ) (bits singularities : ℕ) : ℝ :=
  g * (lambda * bits + θ * singularities)

/-- Main negative logarithmic cost in (11.20). -/
def addressCost {J : Type*} [Fintype J] (g lambda : ℝ)
    (v c covered : J → ℕ) : ℝ :=
  g * ∑ j, ((v j : ℝ) - c j + lambda * v j + (3 / 2 : ℝ) * lambda * covered j)

/-- Explicit exponent (11.21), before the uniform small error. -/
def addressExponent (C d aPlus bMinus b N V : ℝ) : ℝ :=
  C * N + d * ((aPlus - 1) + (b - bMinus)) * N +
    (1 / 4 : ℝ) * d * (b - 1) * N - (1 / 2 : ℝ) * max (V - 2 * d * b * N) 0

/-- Sum over the actual code fiber of a prescribed total count. -/
def addressMass {Code : Type*} (mass : Code → ℝ≥0∞) (count : Code → ℕ)
    (v : ℕ) : ℝ≥0∞ := ∑' c : {c // count c = v}, mass c.val

/-- Uniform o(N+V), including codes with unbounded V. The same deterministic
epsilon sequence works for every code at the same sequence index. -/
def UniformAddressError {Code : ℕ → Type*} (N : ℕ → ℝ)
    (V error : (n : ℕ) → Code n → ℝ) : Prop :=
  ∃ ε : ℕ → ℝ, (∀ n, 0 ≤ ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
    ∀ n c, |error n c| ≤ ε n * (N n + V n c)

/-- Weighted forced-size mass before the time-position sum. -/
def forcedSizeMoment (θ fine coarse : ℝ) : ℝ≥0∞ :=
  ∑' x : ℤ, if coarse < |(x : ℝ)| then
    F10.rawWeight x * ENNReal.ofReal ((1 + |(x : ℝ)| / fine) ^ θ) else 0

/-- Normalized position sum; zero on an empty box, by the field convention. -/
def positionAverage (F : ℤ → ℝ) (box : Finset ℤ) : ℝ :=
  (∑ q ∈ box, F q) / box.card

example (g : ℝ) : equalityGain (J := Fin 0) g (fun _ => 0) (fun _ => 0)
    (fun _ => 0) = 0 := by simp [equalityGain]
example (g lambda θ : ℝ) : shellGain g lambda θ 0 0 = 0 := by simp [shellGain]
example (g lambda : ℝ) : addressCost (J := Fin 0) g lambda (fun _ => 0)
    (fun _ => 0) (fun _ => 0) = 0 := by simp [addressCost]
example (C d a b' b N : ℝ) : addressExponent C d a b' b N (2*d*b*N) =
    C*N + d*((a-1)+(b-b'))*N + (1/4:ℝ)*d*(b-1)*N := by
  simp [addressExponent]
example : addressMass (fun _ : Empty => (0 : ℝ≥0∞)) (fun _ => 0) 0 = 0 := by
  simp [addressMass]
example {Code : ℕ → Type*} (N : ℕ → ℝ) (V : (n : ℕ) → Code n → ℝ) :
    UniformAddressError N V (fun _ _ => 0) := by
  exact ⟨fun _ => 0, fun _ => le_rfl, tendsto_const_nhds, by simp⟩
example (F : ℤ → ℝ) : positionAverage F ∅ = 0 := by simp [positionAverage]

end CriticalFK.S22
