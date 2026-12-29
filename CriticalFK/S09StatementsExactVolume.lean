import CriticalFK.S09DefsMarked
import CriticalFK.S09StatementsSelection
import CriticalFK.S09StatementsJoint

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.S09

/-- General joint finite-observation reservoir theorem. E contains ALL
retained compatible path pieces and extra outside readouts, jointly; the
last vector holds outside contributions to the tested ancestor masses.
from: U5_18a, U5_18b, U5_18c, P5_17. -/
def ExactVolumeKernelTransfer : Prop :=
  ∀ (O E : Type) [MeasurableSpace O] [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] (J : ℕ) (ρ : ℕ → Measure O) (p N : ℕ → O → ℕ)
    (read : ℕ → O → E) (a : ℕ → O → Fin J → ℝ) (contains : Fin J → Bool)
    (ν : Measure (E × ℝ × ℝ × (Fin J → ℝ))),
    (∀ n, IsFiniteMeasure (ρ n)) →
    (∀ n, Measurable (p n) ∧ Measurable (N n) ∧ Measurable (read n) ∧ Measurable (a n)) →
    (∃ ulo uhi : ℝ, 0 < ulo ∧ ulo < uhi ∧ ∀ᶠ n in atTop, ∀ᵐ o ∂ρ n,
      ulo ≤ p n o / S03.B n ∧ p n o / S03.B n ≤ uhi ∧ N n o % 2 = p n o % 2) →
    FiniteWeakly (fun n => (ρ n).map (fun o =>
      (read n o, (p n o : ℝ) / S03.B n, (N n o : ℝ) / (2 * n), a n o))) ν →
    FiniteWeakly
      (fun n => (exactVolumeIntensity (outsideFillings (ρ n) (p n))
        (outsideTotal (N n)) n).map (fun x =>
          (read n x.1, fun j => a n x.1 j + if contains j then
            (S03.diskVolume x.2.2 : ℝ) / (2 * n) else 0)))
      ((ν.withDensity (fun x => ENNReal.ofReal (S03.d x.2.1 (1 - x.2.2.1)))).map
        (fun x => (x.1, substituteAncestorMass contains x.2.2.2 x.2.2.1)))

/-- Actual fixed-size marked spatial/area/full-tour comparison. Its target
is the prescribed Pcrit counting Palm law, with iid marks and fair side.
All n+1 edge counts occur, never an even-only subsequence.
from: U5_18a, U5_18b, U5_18c, U5_18d, P3_1, P5_9, P5_16, P5_17. -/
def FixedSizeMarkedComparison : Prop :=
  ∀ a b : ℝ, 0 < a → a < b →
    sphereMarkedLaw {y | intrinsicLength y.1.1.1 y.2.1 = a ∨
      intrinsicLength y.1.1.1 y.2.1 = b} = 0 →
    GoodSubsequences (finiteWindowLaw a b) (sphereWindowLaw a b)
      (fun _ x y => MarkedComparison x y)

/-- P5.18, pp.83–85: joint exact-volume transfer for every finite outside
observation vector, and actual Palm-coupled spatial, area and all-loop
comparison. Different finite tests may choose different deeper reservoirs.
from: ExactVolumeKernelTransfer, FixedSizeMarkedComparison,
CountableObservationTransfer, P3_1, P5_9. -/
def P5_18 : Prop := ExactVolumeKernelTransfer ∧ FixedSizeMarkedComparison ∧
  CountableObservationTransfer

/-- Counting exhaustion after the count has stabilized. This isolated
assembly statement removes the central mark and recouples fresh iid area
marks. The premise is written as the actual window assertions, not an
unproved imported theorem. Increasing windows exhaust all true CLE loops.
from: U5_19a, U5_19b, P5_9, L5_8, T1_1. -/
def CountingExhaustion : Prop :=
  (∀ a b : ℝ, 0 < a → a < b →
    sphereMarkedLaw {y | intrinsicLength y.1.1.1 y.2.1 = a ∨
      intrinsicLength y.1.1.1 y.2.1 = b} = 0 →
    GoodSubsequences (finiteWindowLaw a b) (sphereWindowLaw a b)
      (fun _ x y => MarkedComparison x y)) →
    GoodSubsequences finiteSphereLaw sphereSamplingLaw (fun _ x y => OrdinaryComparison x y)

end CriticalFK.S09
