import CriticalFK.S19StatementsSpine
import CriticalFK.S19DefsExperiments
import CriticalFK.S03DefsKernels
import CriticalFK.S09DefsConditioning

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology Classical
namespace CriticalFK.S19

/-- U10.7-degree, p.176. Occupied-edge splitting preserves the FK weight;
its binomial injection yields exponential root-degree tails, both primal and
dual, and logarithmic maxima under the ORIGINAL rooted law.
from: P3_1, E1_1. -/
def U10_7_degree : Prop :=
  (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n in atTop, ∀ d : ℕ,
    1 ≤ d → d ≤ 2 * (n + 1) →
    ST1.FiniteModel.finiteModelMeasure (size n) {x |
      d ≤ incidenceDegree (ST1.representative x).1.val (ST1.root (size n))} ≤
      ENNReal.ofReal (C * Real.exp (-c * d))) ∧
  (∃ A > 0, Tendsto (fun n => ST1.FiniteModel.finiteModelMeasure (size n)
    {x | ¬ DegreeBound x (A * Real.log (n + 1 : ℝ))}) atTop (𝓝 0))

def MarginalVolumeTransfer : Prop := ∀ a b : ℝ, 0 < a → a < b →
  ∃ C > 0, ∀ᶠ n in atTop, ∀ k l : ℕ,
    PerimeterWindow a b n k → PerimeterWindow a b n l →
    (∀ F : S03.Disk k → ℝ≥0∞, Measurable F →
      (n : ℝ≥0∞) * (∫⁻ D, F D.1 ∂ S03.constrainedPair n k l) ≤
        ENNReal.ofReal C * ∫⁻ D, F D ∂ S03.criticalDisk k) ∧
    (∀ F : S03.Disk l → ℝ≥0∞, Measurable F →
      (n : ℝ≥0∞) * (∫⁻ D, F D.2 ∂ S03.constrainedPair n k l) ≤
        ENNReal.ofReal C * ∫⁻ D, F D ∂ S03.criticalDisk l)

def LocalPrimalJoins : Prop := ∀ (n : ℕ+) (M : ST1.PlanarMap n) (D : ℕ),
  (∀ a, incidenceDegree (ST1.faceRotation M.val) a ≤ D) →
  ∀ J : ℕ, ∀ v : Fin (J + 1) → ST1.Dart n,
    (∀ i : Fin J,
      S03.faceOf M (v i.castSucc) = S03.faceOf M (v i.succ)) →
    ST1.graphDistance M.val ((ST1.vertexGraph M.val).connectedComponentMk (v 0))
      ((ST1.vertexGraph M.val).connectedComponentMk (v (Fin.last J))) ≤ J * D

/-- L10.7, p.176. Marginal reservoir domination, logarithmic degree event,
and deterministic primal conversion of every bounded incidence chain. There is
NO joint domination after exact total-volume conditioning.
from: L3_6, P5_18, C5_19, P10_6, U10_7_degree. -/
def L10_7 : Prop := MarginalVolumeTransfer ∧ LocalPrimalJoins ∧
  ∃ A > 0, Tendsto (fun n => ST1.FiniteModel.finiteModelMeasure (size n)
    {x | ¬ DegreeBound x (A * Real.log (n + 1 : ℝ))}) atTop (𝓝 0)

/-- U10.8-parameters, pp.176–177. Delta precedes b−1; all terminal,
recurrence and band margins are STRICT. The chronological grid diverges
uniformly throughout the tested range.
from: L10_1, P9_9, E9_13, D10_2. -/
def U10_8_parameters : Prop :=
  (∀ ξ > (1 / 4 : ℝ), ∃ e : Exponents, e.Admissible ξ ∧
    e.rho < e.s - (e.b - 1) ∧
    e.delta < e.sigma - e.rho * (1 - e.delta / 2) ∧
    (e.rho + e.b - 1) * (1 - e.delta / 2) < e.sigma ∧
    ∃ c₂ η : ℝ, 0 < c₂ ∧ 0 < η ∧
      η < e.rho - (1 - e.rho) * c₂ ∧
      1 - e.sigma - (1 - η) * (1 - e.delta) / (1 + c₂) < 0) ∧
  (∀ e ξ, e.Admissible ξ → ∀ C > 0, ∀ R : ℝ,
    ∃ P₀ > 1, ∀ P ≥ P₀, ∀ p k N, TestedRange e C P p k N →
      R < timeWidth (F14.segmentBudget p) (e.b * N) ∧
      (N : ℝ) + e.delta * Real.log P - 1 < Real.log p)

/-- D10.8, p.177. The repaired good-time witness is measurable and its
least-index selection is an actual witness. This is a predicate on the supplied
actual segment reader, not a claim for arbitrary nonmeasurable geometry.
from: U10_8_parameters, L10_3; occurrence collar construction. -/
def D10_8 (E : SegmentExperiment) : Prop :=
  ∀ p e c P k N, e.Admissible E.xi → c.Admissible →
    MeasurableSet {x | BadTimeSuccess (E.geometry p x) e c
      (S18.scale E.quantiles P) (F14.segmentBudget p) k N} ∧
    (∀ t, Measurable (fun x => firstWitness (E.geometry p x) e c
      (S18.scale E.quantiles P) (F14.segmentBudget p) k N t)) ∧
    (∀ t j, MeasurableSet {x | GoodWitness (E.geometry p x) e c
      (S18.scale E.quantiles P) (F14.segmentBudget p) k N t j}) ∧
    ∀ x t j, firstWitness (E.geometry p x) e c
      (S18.scale E.quantiles P) (F14.segmentBudget p) k N t = some j →
      GoodWitness (E.geometry p x) e c
        (S18.scale E.quantiles P) (F14.segmentBudget p) k N t j

/-- P10.9, p.177. Arbitrarily strong exponential failure bound, simultaneous
over EVERY base interval, constants chosen before the sample or tested scales.
The realization/geometry/scale parameters are the actual owner-supplied data;
they do not carry this estimate as an assumption.
from: D10_8, L10_4, P10_13, L10_14, L10_15, L10_16, P11_13. -/
def P10_9 (E : SegmentExperiment) : Prop :=
  ∀ e c, e.Admissible E.xi → c.Admissible → ∀ B C : ℝ, 0 < B → 0 < C →
    ∃ A P₀ : ℝ, 0 < A ∧ 1 < P₀ ∧ ∃ N₀ : ℕ, ∀ P ≥ P₀,
      ∀ p k N, N₀ ≤ N → TestedRange e C P p k N →
      (E.realization p).law {x | ¬ BadTimeSuccess (E.geometry p x) e c
        (S18.scale E.quantiles P) (F14.segmentBudget p) k N} ≤
          ENNReal.ofReal (A * Real.exp (-B * N))

end CriticalFK.S19
