import CriticalFK.S05Statements2
import CriticalFK.S05DefsAuxiliary

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.S05

/-- U4.4-restart, p.42. Geometric strong Markov survives independent initial
field enlargement. A surviving selected length jump is a completed zero-gap
geometric stop, not a stop during a positive loop tour. For almost every split, p.43:
"we only use almost everywhere initial perimeter/split prescriptions".
from: U4_4_clock, U4_4_exploration; X-MSW-percolations. -/
def U4_4_restart : Prop :=
  IndependentFieldRestart ∧
  ∀ γ : ℝ, Subcritical γ → ∀ᵐ z ∂volume.restrict positiveSplits, ∀ τ : E → ℝ≥0,
  IsCompletedLengthStop (pinchExplorationLaw γ z) τ →
  (∀ᵐ e ∂pinchExplorationLaw γ z, Survives e (τ e) → SelectedJump e (τ e)) →
  (∀ s : ℝ≥0,
    MeasurableSet[enlargedGeometricPast (J γ z) (kappa γ) s]
      {p : MarkedD × Geometry |
        let e := pinchRun γ p.1 p.2
        (if Survives e (τ e) then
          (completeAt γ p.1 p.2 (τ e) : ℝ≥0∞) else ⊤) ≤ s}) ∧
  ∀ᵐ p ∂(J γ z).prod (branchLaw (kappa γ)),
    let e := pinchRun γ p.1 p.2
    Survives e (τ e) → ZeroGap p.2 (completeAt γ p.1 p.2 (τ e))

/-- U4.4-splitkernel, p.43. A source plus a fresh length sample gives the
ordinary twice-typical field marginal even at a prescribed target split.
Joint fields, finite measures and all marks converge; the compact positive
parameter uniformity is stated sequentially and by continuous test functions.
from: S04.L4_4, S04.L4_5; X-DMS. -/
def U4_4_splitkernel : Prop :=
  (∀ γ : ℝ, Subcritical γ ∨ γ = 2 → ∀ z ∈ positiveSplits,
    IsProbabilityMeasure (auxiliaryClosedLaw γ z) ∧
    (auxiliaryClosedLaw γ z).map (fun p => p.1.1.1) = S04.diskLaw γ (total z)) ∧
  (∀ γ : ℝ, Subcritical γ → ∀ zn : ℕ → Split,
    (∀ n, zn n ∈ positiveSplits) → ∀ z ∈ positiveSplits,
    Tendsto zn atTop (𝓝 z) →
      S04.WeakLaw atTop (fun n => auxiliaryClosedLaw γ (zn n)) (auxiliaryClosedLaw γ z)) ∧
  (∀ γ : ℕ → ℝ, (∀ n, Subcritical (γ n)) → Tendsto γ atTop (𝓝 2) →
    ∀ zn : ℕ → Split, (∀ n, zn n ∈ positiveSplits) →
    ∀ z ∈ positiveSplits, Tendsto zn atTop (𝓝 z) →
      S04.WeakLaw atTop (fun n => auxiliaryClosedLaw (γ n) (zn n))
        (auxiliaryClosedLaw 2 z)) ∧
  ∀ γ : ℕ → ℝ, (∀ n, Subcritical (γ n)) → Tendsto γ atTop (𝓝 2) →
    ∀ C : Set Split, IsCompact C → C ⊆ positiveSplits →
    ∀ f : BoundedContinuousFunction AuxiliaryD ℝ, ∀ ε > 0,
      ∀ᶠ n in atTop, ∀ z ∈ C,
        |(∫ d, f d ∂auxiliaryClosedLaw (γ n) z) -
          ∫ d, f d ∂auxiliaryClosedLaw 2 z| < ε

/-- U4.4-postmap, p.43. Later maps in the TRUE post-jump disk converge
uniformly on its closure; the source-plus-fresh-mark automorphisms do not
escape on compact positive survival windows. This strengthens kernel
convergence, which alone would not control boundary fjords. The clause about whole
charts at a random time is said on the sample space.
from: U4_4_restart, P4_6, U4_4_splitkernel, S04.L4_5. -/
def U4_4_postmap : Prop :=
  ∀ γ : ℝ, Subcritical γ → ∀ᵐ z ∂volume.restrict positiveSplits,
  ∀ τ : E → ℝ≥0, IsCompletedLengthStop (pinchExplorationLaw γ z) τ →
  (∀ᵐ e ∂pinchExplorationLaw γ z, Survives e (τ e) → SelectedJump e (τ e)) →
  (∀ᵐ p ∂(J γ z).prod (branchLaw (kappa γ)),
    let e : E := pinchRun γ p.1 p.2
    Survives e (τ e) →
    (∀ᶠ n in atTop, Survives e (dyadicAbove n (τ e))) ∧
    UniformClosedLimit (postMap e (τ e)) id ∧
    (∀ c, e.remaining (τ e) = some c →
      c.source = c.disk.2 ∧
      (S04.arcMeasure c.boundary c.source c.target univ).toReal = (e.lengths.val (τ e)).1 ∧
      (c.boundary univ).toReal - (e.lengths.val (τ e)).1 = (e.lengths.val (τ e)).2)) ∧
  ∀ M : ℝ≥0, ∀ δ R : ℝ, 0 < δ → δ < R →
    let A := {e : E | τ e ≤ M ∧ CompactSurvival e.lengths e.lifetime (τ e) δ R}
    ∀ ε > 0, ∃ r : ℝ, r < 1 ∧ ∀ n : ℕ,
      postSampleLaw ((pinchExplorationLaw γ z).restrict A) τ
        {p | r < ‖postAutoParameter γ τ n p‖} < ENNReal.ofReal ε

/-- L4.7-stopping, pp.42–43. Finite completed-child product tests pass from
dyadic times to a selected stopping jump; the selected jump is included and
J is evaluated at the POST split. Bounded compact localizations exhaust the
whole surviving stopped law. from: P4_6, U4_4_postmap, U4_4_splitkernel,
U4_4_restart, S04.L4_4. -/
def L4_7_stopping : Prop := StoppingFactorization

/-- General density-of-full-start-sets step of L4.7, p.43. All required
countable intersections precede the deterministic selection.
from: elementary Lebesgue positivity of balls in the open quadrant. -/
def L4_7_denseStarts : Prop :=
  ∀ G : ℕ → Set Split, FullStartSets G → ∀ z ∈ positiveSplits,
  ∃ zn : ℕ → Split,
    (∀ n, zn n ∈ G n ∧ dist (zn n) z < 1 / ((n : ℝ) + 1)) ∧
    Tendsto zn atTop (𝓝 z)

/-- L4.7, pp.42–43. Stopping-jump factorization and approximation of every
positive critical prescription by good subcritical starts. No exploration
convergence or critical cutting law is asserted here.
from: L4_7_stopping, L4_7_denseStarts, U4_4_splitkernel. -/
def L4_7 : Prop := StoppingFactorization ∧ PrescribedStartApproximation

end CriticalFK.S05
