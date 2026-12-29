import CriticalFK.S19StatementsAnalytic1
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.ContDiff.Defs

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology Classical
namespace CriticalFK.S19
open F14

/-- U10.5-volume, p.174. Finite positive mean, correct critical derivative
and both equivalents, with the critical limit before the perimeter limit.
from: L3_3, L3_4, E3_4, E3_5; X-DSHPW, X-BBG. -/
def U10_5_volume : Prop :=
  meanVolume 0 = 0 ∧
  (∀ p > 0, 0 < meanVolume p ∧ meanVolume p < ∞) ∧
  (∀ p > 0, ∀ c > S03.cStar,
    (∫ d, (S03.diskVolume d : ℝ) ∂ S03.boltzmannDisk p (1 / (2 * c))) =
      -c * deriv (fun u => S03.F p (1 / (2 * u))) c / S03.F p (1 / (2 * c))) ∧
  (∀ p > 0, ∃ d : ℝ,
    Tendsto (fun c => deriv (fun u => S03.F p (1 / (2 * u))) c)
      (𝓝[>] S03.cStar) (𝓝 d) ∧ V p = -S03.cStar * d / S03.F p S03.X) ∧
  Tendsto (fun p => V p / (S03.cStar ^ 2 / (4 * S03.f p))) atTop (𝓝 1) ∧
  Tendsto (fun p : ℕ => V p / (Real.pi ^ 2 / 4 * p ^ 2 / Real.log p)) atTop (𝓝 1)

/-- U10.5-kernel, p.174. Exposed plus fresh child volume is conserved in
expectation; the exact volume kernel is substochastic and kills at each fixed
positive perimeter. The completed chain has its stated finite-dimensional laws.
from: D10_2, L3_2, U10_5_volume, L10_4. -/
def U10_5_kernel : Prop :=
  (∀ p > 0, meanVolume p = expectedExposed p +
    ∑' q : ℕ+, meanChildren p q * meanVolume q) ∧
  (∀ p, K p 0 = 0 ∧ ∑' q : ℕ+, K p q ≤ 1) ∧
  (∀ p > 0, ∑' q : ℕ+, K p q < 1) ∧
  (∀ p, IsProbabilityMeasure (treeLaw p)) ∧
  (∀ p, IsProbabilityMeasure (spineLaw (killedTransition K) p) ∧
    HasSpineCylinders (killedTransition K) p (spineLaw (killedTransition K) p)) ∧
  (∀ P ≥ 0, ∀ p, IsProbabilityMeasure (spineLaw (upperTransition K P) p) ∧
    HasSpineCylinders (upperTransition K P) p (spineLaw (upperTransition K P) p))

/-- U10.5-telescope, p.174. A pathwise identity for ANY finite word and
ANY test function, then its power and logarithmic specializations. No integrable
envelope or optional stopping is assumed here. from: D10_2, L3_2. -/
def U10_5_telescope : Prop :=
  (∀ (F : ℕ → ℝ) p w, ((children p w).map F).sum - F p = driftSum F p w) ∧
  ∀ p > 0, ∀ w z j,
    powerSum p w z j - (if j = 0 then 1 else 0) =
      driftSum (fun q => ratioMoment p q z j) p w

/-- U10.5-generator, pp.174–175. Symmetric PV, uniform convergence of
two derivatives on a neighborhood of two, and the nondegenerate double zero.
Nearby-power absolute envelopes are stated explicitly, rather than inferred
from finite stopping time. from: E5_1, L3_3, L5_10, U10_5_telescope; X-DSHPW. -/
def U10_5_generator : Prop := ∃ η : ℝ, 0 < η ∧ η < 1 ∧
  (∀ z ∈ Icc (2 - η) (2 + η),
    (∀ ε > 0, Tendsto (fun R : ℝ =>
      ∫ v in {v | -(1 / 2 : ℝ) ≤ v ∧ v ≤ R ∧ ε ≤ |v|}, generatorIntegrand z v)
        atTop (𝓝 (generatorTail z ε))) ∧
    Tendsto (generatorTail z) (𝓝[>] 0) (𝓝 (generator z))) ∧
  ContDiffOn ℝ 2 generator (Icc (2 - η) (2 + η)) ∧
  (∀ᶠ p in atTop, ContDiffOn ℝ 2 (oneStepGenerator p) (Icc (2 - η) (2 + η))) ∧
  (∀ ε > 0, ∀ᶠ p in atTop, ∀ z ∈ Icc (2 - η) (2 + η), ∀ j ≤ 2,
    |iteratedDeriv j (oneStepGenerator p) z - iteratedDeriv j generator z| < ε) ∧
  generator 2 = 0 ∧ deriv generator 2 = 0 ∧ 0 < iteratedDeriv 2 generator 2 ∧
  (∀ p > 0, ∀ z ∈ Icc (2 - η) (2 + η), ∀ j ≤ 2,
    Summable (fun a : Step => (stepAtom p a).toReal *
      |ratioMoment p (a.next p) z j + ratioMoment p a.child z j -
        (if j = 0 then 1 else 0)|))

/-- U10.5-moment-transfer, p.175. Two nearby powers control both ratio
tails and justify replacement by EXACT expected volume. This includes absolute
summability, the stopped-duration lower bound and the global Potter bound.
from: U10_5_volume, U10_5_generator, L10_4, L5_10, E5_1. -/
def U10_5_moment_transfer : Prop := ∃ η c C : ℝ,
  0 < η ∧ η < 1 ∧ 0 < c ∧ c ≤ C ∧
  (∀ᶠ p in atTop,
    (∑' w : Word, (wordMass p w).toReal * w.length) / timeUnit p ∈ Icc c C ∧
    expectedPower p (2 - η) 0 + expectedPower p (2 + η) 0 ≤ C ∧
    expectedPower p 2 2 ∈ Icc c C ∧
    ∀ j ≤ 2, Summable (fun w : Word => (wordMass p w).toReal * |powerSum p w 2 j|)) ∧
  Tendsto (fun p => expectedPower p 2 0) atTop (𝓝 1) ∧
  Tendsto (fun p => expectedPower p 2 1) atTop (𝓝 0) ∧
  (∀ (δ : ℝ), δ > 0 → ∃ Cδ > 0, ∀ p > 0, ∀ q > 0,
    V q / V p ≤ Cδ * (((q : ℝ) / p) ^ (2 - δ) + ((q : ℝ) / p) ^ (2 + δ))) ∧
  (∀ a > 0, ∀ A > a, ∀ ε > 0, ∀ᶠ p : ℕ in atTop, ∀ q : ℕ,
    (q : ℝ) / p ∈ Icc a A → |V q / V p / (((q : ℝ) / p) ^ 2) - 1| < ε) ∧
  (∀ j ≤ 2, Tendsto (fun p => logMoment K p j - expectedPower p 2 j) atTop (𝓝 0)) ∧
  (∀ᶠ p in atTop, expMoment K p (η / 2) ≤ ENNReal.ofReal C)

/-- L10.5, pp.174–175. The full volume and killed logarithmic-spine
contract, uniform in positive integer perimeter, with no logarithm at zero.
from: U10_5_volume, U10_5_kernel, U10_5_telescope, U10_5_generator,
U10_5_moment_transfer, L10_4. -/
def L10_5 : Prop :=
  meanVolume 0 = 0 ∧ (∀ p > 0, 0 < meanVolume p ∧ meanVolume p < ∞) ∧
  Tendsto (fun p => V p / (S03.cStar ^ 2 / (4 * S03.f p))) atTop (𝓝 1) ∧
  LogKernelContract K ∧
  (∀ᶠ p in atTop, ∀ j ≤ 2,
    Summable (fun q : ℕ+ => (K p q).toReal * |Real.log ((q : ℝ) / p) ^ j|))

end CriticalFK.S19
