import CriticalFK.S15DefsClocks
import CriticalFK.S15StatementsBudgets

/-! Explicit clock obligations for U8.5-tight, repair G6. The constructors are
total; none of these regularity facts is stored in a data structure. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.S15

/-- U8.5-tight, p.146. Positive-resolution first exits terminate, are ordered,
and their number is controlled by the multiplicity-sensitive advance count.
from: uniform continuity of a continuous path on the closed unit interval. -/
def U8_5_clock_exits : Prop :=
  ∀ (γ : Curve ℂ) (s : ℝ), 0 < s →
    (∃ n, greedyTime γ s n = 1) ∧
    (∀ j, 0 ≤ greedyTime γ s j ∧ greedyTime γ s j ≤ 1) ∧
    (∀ j < terminalExit γ s, greedyTime γ s j < greedyTime γ s (j+1)) ∧
    ((completeExits γ s).card : ℝ≥0∞) ≤ exitCount γ s

/-- U8.5-tight, p.146. The explicit clock and its inverse are measurable in
the path, strictly increasing and continuous. Every fallback is inactive.
The base clock handles constant paths and resolutions with zero exits.
from: U8.5-clock_exits; uniform convergence of the summable clock series. -/
def U8_5_clock_regular : Prop :=
  (∀ (s : ℝ), 0 < s →
    (∀ n, Measurable (fun γ : Curve ℂ => greedyTime γ s n)) ∧
    Measurable (fun γ : Curve ℂ => terminalExit γ s)) ∧
  Measurable (retimedPath : Curve ℂ → Curve ℂ) ∧
  ∀ γ : Curve ℂ,
    1 ≤ unnormalizedClock γ 1 ∧ unnormalizedClock γ 1 ≤ 2 ∧
    exitClock γ 0 = 0 ∧ exitClock γ 1 = 1 ∧
    ContinuousOn (exitClock γ) (Icc 0 1) ∧
    StrictMonoOn (exitClock γ) (Icc 0 1) ∧
    ∃ f : Time ≃ₜ Time, IncreasingClock f ∧
      (∀ u : Time, ((f u : Time) : ℝ) = inverseClock γ u) ∧
      retimedPath γ = γ.comp (⟨f, f.continuous⟩ : C(Time, Time))

/-- U8.5-tight, p.146. A bound at ONE resolution gives a deterministic modulus
after the clock change. Only finitely many resolutions are bounded at a time.
from: U8.5-clock_exits, U8.5-clock_regular; the first-exit interval sandwich. -/
def U8_5_clock_modulus : Prop :=
  ∀ (γ : Curve ℂ) (k M : ℕ),
    (completeExits γ ((2 : ℝ)^(-(k : ℤ)))).card ≤ M →
    ∀ u v : Time,
      |(u : ℝ) - (v : ℝ)| < (2 : ℝ)^(-((k+3 : ℕ) : ℤ)) / (M+1) →
      dist (retimedPath γ u) (retimedPath γ v) ≤ 4 * (2 : ℝ)^(-(k : ℤ))

/-- U8.5-tight, p.146. The actual explicit measurable reparametrization is
sufficient for tightness; no unspecified sample-dependent clocks are needed.
from: U8.5-clock_modulus, U8.5-tight's expected advance bounds; Prokhorov. -/
def U8_5_clock_tight : Prop :=
  ∀ (Q : ℕ → Measure (Curve ℂ)) (K : Set ℂ) (δ : ℝ),
    IsCompact K → 0 < δ → (∀ j, FlowIn (Q j) K δ) →
    (∀ s : ℝ, 0 < s → ∃ C : ℝ≥0∞, C < ∞ ∧
      ∀ᶠ j in atTop, ∫⁻ γ, exitCount γ s ∂Q j ≤ C) →
    IsTightMeasureSet {ν | ∃ j, ν = (Q j).map retimedPath}

end CriticalFK.S15
