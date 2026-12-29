import CriticalFK.S15DefsWalk
import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.S15

/-- U8.2-tilt, pp.140–141. A centered Gaussian nested-circle vector with
Cov(H_j,H_l)=T min(j,l)+c₀ has independent variance-T increments; the exact
critical tilt makes 2Tj-H_j a centered-increment walk. Moving centers are allowed
in the covariance clause, provided the disks are nested, not just their radii.
from: X-Gaussian. -/
def U8_2_tilt : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (H : ℕ → Ω → ℝ) (T : ℝ≥0) (c₀ : ℝ), 0 < T → 0 ≤ c₀ →
    IsGaussianProcess H P → (∀ j, Measurable (H j)) →
    (∀ j, ∫ ω, H j ω ∂P = 0) →
    (∀ j l, covariance (H j) (H l) P = (T : ℝ) * min j l + c₀) →
    (iIndepFun (fun j ω => H (j+1) ω - H j ω) P ∧
      ∀ j, HasLaw (fun ω => H (j+1) ω - H j ω) (gaussianReal 0 T) P) ∧
    ∀ k, IsProbabilityMeasure (criticalTilt P H (fun j => (T : ℝ) * j + c₀) k) ∧
      iIndepFun (fun j : Fin k => fun ω =>
        2 * (T : ℝ) - (H (j.val+1) ω - H j.val ω))
        (criticalTilt P H (fun j => (T : ℝ) * j + c₀) k) ∧
      (∀ j < k, HasLaw (fun ω => 2 * (T : ℝ) - (H (j+1) ω - H j ω))
        (gaussianReal 0 T) (criticalTilt P H (fun j => (T : ℝ) * j + c₀) k)) ∧
      (∀ j ≤ k, ∫ ω, centeredWalk T (fun l => H l ω) j
          ∂criticalTilt P H (fun l => (T : ℝ) * l + c₀) k = -2 * c₀)

/-- U8.2-entropy, p.141. Terminal cell entropy cancels the inverse tilt exactly
at coefficient two. This is pointwise and needs no spatial independence.
from: U8.2-tilt; X-Measure. -/
def U8_2_entropy : Prop :=
  ∀ (T c₀ C H : ℝ) (k n : ℕ), 0 ≤ C → (n : ℝ) ≤ C * Real.exp (2 * T * k) →
    (n : ℝ) * Real.exp (-2 * H + 2 * (T * k + c₀)) ≤
      C * Real.exp (2 * c₀) * Real.exp (2 * (2 * T * k - H))

/-- U8.2-stops, pp.140–141. Reflection controls sampled survival. Overshoot
weighting plus Cauchy–Schwarz permits exponentially many terminal levels.
The bad events below are ARBITRARY events, so this remains a general walk lemma.
from: U8.2-tilt, U8.2-entropy; X-BM. -/
def U8_2_stops : Prop :=
  (∀ T : ℝ≥0, 0 < T → ∃ C : ℝ, 0 < C ∧
    ∀ (x b : ℝ) (J : ℕ), x < b → 1 ≤ J →
      walkLaw T {ω | ∀ j ≤ J, walk x ω j < b} ≤
        ENNReal.ofReal (C * (b - x + 1 + Real.sqrt (Real.log (J + 1))) / Real.sqrt J)) ∧
  (∀ T : ℝ≥0, 0 < T → ∃ C : ℝ, 0 < C ∧
    ∀ (x A B : ℝ) (N J : ℕ) (E : ℕ → Set (ℕ → ℝ)),
      0 ≤ A → 0 ≤ B → (J : ℝ) ≤ Real.exp (A * N) →
      (∀ k, MeasurableSet (E k)) →
      (∀ k, walkLaw T (E k) ≤ ENNReal.ofReal (Real.exp (-B * N))) →
      (∑ k ∈ Finset.range J,
        ∫⁻ ω in E (k+1) ∩ {ω | stoppedAt (walk x ω) 0 (k+1) (3 * N * Real.log 2)},
          ENNReal.ofReal (Real.exp (2 * walk x ω (k+1))) ∂walkLaw T) ≤
        ENNReal.ofReal (C * Real.exp ((A + 6 * Real.log 2 - B / 2) * N)))

/-- U8.2-clumps, p.141. Arbitrarily strong exponential loss bounds for distinct
bounded-last-increment first-hit clumps. The starting point is below ALL tested
labels; no claim is made for a start already above them.
from: U8.2-stops; X-BM. -/
def U8_2_clumps : Prop :=
  ∀ (T : ℝ≥0) (α B : ℝ), 0 < T → 0 < α → 0 < B →
    ∃ U β C : ℝ, 0 < U ∧ 0 < β ∧ 0 < C ∧
      ∀ (N : ℕ) (G : Finset ℤ) (d x : ℝ), 1 ≤ N → GoodLabels α N G →
        (∀ i ∈ G, x < labelHeight d i) →
        walkLaw T {ω | ((boundedLeaders (walk x ω) 0 d U G).card : ℝ) < β * N} ≤
          ENNReal.ofReal (C * Real.exp (-B * N))

/-- U8.2-regression, pp.141–142. Gaussian regression with exactly zero coarser
coefficients and a geometrically decaying finer tail. The covariance assumptions
are the explicit charge norm conditions used in the general regression lemma;
their verification for Poisson/circle charges is a separate geometric clause below.
from: U8.2-tilt; X-Gaussian. -/
def U8_2_regression : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k j : ℕ) (Z : Ω → ℝ) (Δ : Fin k → Ω → ℝ) (m C : ℝ) (T : ℝ≥0),
    j < k → 1 < m → 0 ≤ C → 0 < T →
    IsGaussianProcess (fun a : Option (Fin k) => match a with | none => Z | some l => Δ l) P →
    Measurable Z → (∀ l, Measurable (Δ l)) →
    (∀ l, HasLaw (Δ l) (gaussianReal 0 T) P) → iIndepFun Δ P →
    |∫ ω, Z ω ∂P| ≤ C →
    (∀ l : Fin k, l.val < j → covariance Z (Δ l) P = 0) →
    (∀ l : Fin k, j ≤ l.val →
      |covariance Z (Δ l) P| ≤ C * (T : ℝ) * m ^ (-(l.val - j : ℤ))) →
    let F := restrictionSigma (fun ω l => Δ l ω)
    ∀ᵐ ω ∂P, |P[Z | F] ω| ≤ C * (1 +
      ∑ l : Fin k, if j ≤ l.val then m ^ (-(l.val - j : ℤ)) * |Δ l ω| else 0)

/-- Analytic charge clause of U8.2-regression: zero total mass annihilates a
coarser logarithmic circle potential exactly, including a moving circle center.
from: X-Gaussian (logarithmic circle-potential identity). -/
def U8_2_regression_charge : Prop :=
  ∀ (ν : Measure ℂ) [IsFiniteMeasure ν] (f : ℂ → ℝ) (z : ℂ) (R : ℝ),
    0 < R → Integrable f ν → (∀ᵐ w ∂ν, ‖w-z‖ < R) → (∫ w, f w ∂ν) = 0 →
    ∫ w, f w * (∫ t in Icc (0 : ℝ) (2 * Real.pi),
      -Real.log ‖w - (z + R * Complex.exp (t * Complex.I))‖) ∂ν = 0
end CriticalFK.S15
