import CriticalFK.S22StatementsGraphs
import CriticalFK.S18Defs

noncomputable section
open MeasureTheory Filter
open scoped Topology NNReal ENNReal Classical
namespace CriticalFK.S22

/-- U11.7g, p.212. Monotone bounded bracketing gives inverse calibration on
every deterministic-factor extraction. from: P11.14, E11.22, E11.23, U11.7b.
There is no interchange of an infimum with a limit and no distance moment. -/
def U11_7g : Prop :=
  ∀ (ξ : Set.Ioi (0 : ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
  ∀ (b : ℕ → ℝ) (s : ℕ → ℕ) (c : ℝ≥0),
    (∀ n, 0 < b n) → Tendsto s atTop atTop → 0 < c →
    S03.WeakLimit (fun k => finiteJointMeasure ⟨s k+1, Nat.succ_pos _⟩
      (b (s k))⁻¹.toNNReal) (targetJointMeasure D c) →
    Tendsto (fun k => finiteCalibration D (s k)*b (s k)) atTop (𝓝 (c : ℝ)⁻¹)

/-- Polynomial growth of the cost unit, p.212. General scale function with the
exact one-sided E9.13 bound and S03's normalization, including n=1.
from: P9.9, E9.13. The conclusion is divergence, not a uniform bound on a_n b_n. -/
def CostUnitDiverges : Prop :=
  ∀ (B : ℝ → ℝ) (σ K : ℝ), 0 < σ → 0 < K → 0 < B 1 →
    (∀ P : ℝ, 1 ≤ P → B 1/K*P^σ ≤ B P) →
    Tendsto (fun n : ℕ => B (S03.B (n+1))) atTop atTop

/-- U11.7d, p.212. The calibrated scale vanishes through the full sequence.
from: P9.9, E9.13, U11.7g, P11.14, CostUnitDiverges. -/
def U11_7d : Prop :=
  ∀ (ξ : Set.Ioi (0 : ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
    Tendsto (finiteCalibration D) atTop (𝓝 0)

/-- Rescaling compact distance graphs, p.212. All sets must be nonempty and
compact: real hausdorffDist gives junk on an empty/nonempty pair.
from: U11.7a. General deterministic statement. -/
def GraphRescaling : Prop :=
  ∀ (S : Type) [MetricSpace S] [CompactSpace S] [Nonempty S]
    (K : ℕ → Set (S × S × ℝ)) (D : S → S → ℝ) (a : ℕ → ℝ) (c : ℝ),
    (∀ n, IsCompact (K n) ∧ (K n).Nonempty) →
    Continuous (Function.uncurry D) → 0 < c →
    Tendsto (fun n => Metric.hausdorffDist (K n) (distanceGraph (fun x y => c*D x y)))
      atTop (𝓝 0) → Tendsto a atTop (𝓝 c⁻¹) →
    Tendsto (fun n => Metric.hausdorffDist (rescaleGraph (a n) (K n))
      (distanceGraph D)) atTop (𝓝 0)

/-- General subsequence principle, p.212. It needs no additional tightness
assumption once each subsequence has a convergent further subsequence.
from: elementary topology. -/
def CommonSubsequenceLimit : Prop :=
  ∀ (E : Type) [TopologicalSpace E] (x : ℕ → E) (y : E),
    (∀ s : ℕ → ℕ, StrictMono s → ∃ t : ℕ → ℕ, StrictMono t ∧
      Tendsto (fun n => x (s (t n))) atTop (𝓝 y)) → Tendsto x atTop (𝓝 y)

/-- U11.7e, p.212. Continuous rescaling removes c and yields the whole joint
limit, including mesh. from: P11.14, U11.7g, U11.7d, GraphRescaling,
CommonSubsequenceLimit. The prescribed field/area dependence and independent
CLE are retained by targetJointMeasure. -/
def U11_7e : Prop :=
  ∀ (ξ : Set.Ioi (0 : ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
    S03.WeakLimit (fun n => finiteJointMeasure ⟨n+1, Nat.succ_pos n⟩
      (finiteCalibration D n).toNNReal) (targetJointMeasure D 1)

/-- L11.15, pp.211–212. One deterministic positive vanishing scale gives
joint convergence through every positive integer edge count.
from: T1.1, P11.14, U11.7b, E11.22, U11.7c, E11.23, U11.7g, U11.7d,
U11.7e, E9.13. Includes both (1.6) and (1.7) in one state space. -/
def L11_15 : Prop :=
  ∀ (ξ : Set.Ioi (0 : ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
    ∃ a : ℕ → ℝ, (∀ n, 0 < a n) ∧ Tendsto a atTop (𝓝 0) ∧
      S03.WeakLimit (fun n => finiteJointMeasure ⟨n+1, Nat.succ_pos n⟩
        (a n).toNNReal) (targetJointMeasure D 1)

/-- U11.7f, p.212. The independently constructed critical sphere and the
calibrated full convergence give Theorem 1.2. from: T1.1, L11.15. -/
def U11_7f : Prop := ST2.CriticalSphereLaw ST2.Pcrit ∧ L11_15

end CriticalFK.S22
