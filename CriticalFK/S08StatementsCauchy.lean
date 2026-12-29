import CriticalFK.S08DefsLocalLimits
import Mathlib.Data.Int.Interval

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.S08
open F14

/-- L5.10d, pp.72–73: the f_l-tilted geometric ring has l/k→1 and UNIFORM
cyclic aperture matching. The geometric variables cease to be independent
after tilt. Central-ring words use the actual S03 link-rooted kernel.
from: S03.L3_2, S03.L3_6, S03.E3_3, E5_1. -/
def L5_10d : Prop :=
  (∀ k : ℕ, 0 < k → IsProbabilityMeasure (ringLaw S03.f k) ∧
    ∀ l : ℕ, ringLaw S03.f k {runs | runs.sum = l} =
      ENNReal.ofReal ((Nat.choose (k + l - 1) l : ℝ) *
        (1 / 2 : ℝ) ^ (k + l) * S03.f l) /
      (∑' j : ℕ, ENNReal.ofReal ((Nat.choose (k + j - 1) j : ℝ) *
        (1 / 2 : ℝ) ^ (k + j) * S03.f j))) ∧
  (∀ ε : ℝ, 0 < ε →
    Tendsto (fun k : ℕ => ringLaw S03.f k
      {runs | |(runs.sum : ℝ) / k - 1| > ε ∨ RingDiscrepancy runs ε}) atTop (𝓝 0)) ∧
  (∀ k l : ℕ → ℕ, Tendsto k atTop atTop → Tendsto l atTop atTop →
    Tendsto (fun n => (l n : ℝ) / k n) atTop (𝓝 1) → ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => S03.ringWordLaw (k n) (l n)
        {w | ∃ i : Fin (k n + l n),
          |(S03.wordRank w i true : ℝ) / k n - (S03.wordRank w i false : ℝ) / l n| > ε})
        atTop (𝓝 0))

/-- L5.10e, p.73: the marked iid REFERENCE walk converges in vector J1
to two independent Cauchy coordinates with Levy density dx/(2|x|²).
The bounded signed truncated mean is retained: no first absolute moment or
finite-coordinate independence is asserted.
from: S03.E3_3, through E5_1, S03.U3_criticalDisk and S03.U3_smooth (P162); X_LevyBasic; F05's
clock and J1 carrier are reused. -/
def L5_10e : Prop :=
  IsProbabilityMeasure rawSequenceLaw ∧
  (∀ n, rawSequenceLaw.map (fun w (i : Fin n) => w i) =
    rawWordLaw S03.cStar S03.f S03.gTilde n) ∧
  (∀ sign : Bool, Tendsto (fun j : ℕ =>
    sideWeight S03.cStar S03.f S03.gTilde (if sign then (j : ℤ) else -(j : ℤ)) /
      (Real.log j / (Real.pi ^ 2 * (j : ℝ) ^ 2))) atTop (𝓝 1)) ∧
  (∃ C : ℝ, 0 < C ∧ ∀ K : ℕ,
    |∑ d ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
      (d : ℝ) * sideWeight S03.cStar S03.f S03.gTilde d| ≤ C ∧
    (∑ d ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
      (d : ℝ) ^ 2 * sideWeight S03.cStar S03.f S03.gTilde d) ≤
      C * K * Real.log (K + 2)) ∧
  (∀ P : ℕ → ℝ, (∀ n, 1 < P n) → Tendsto P atTop atTop →
    ∀ z : ℕ → ℝ × ℝ, ∀ z₀, Tendsto z atTop (𝓝 z₀) →
      S03.WeakLimit (fun n => rawSequenceLaw.map (rawSequencePath (P n) (z n)))
        (rawLimitLaw z₀)) ∧
  (∀ a b : ℝ, 0 < a → a < b →
    Tendsto (fun P : ℝ => F05.peelingTime P *
      (rawMoveLaw S03.cStar S03.f S03.gTilde
        {x | x.1 = .left ∧ (x.2 : ℝ) / P ∈ Ioo a b}).toReal)
      atTop (𝓝 (∫ x in Ioo a b, 1 / (2 * x ^ 2)))) ∧
  (∀ t : ℝ≥0, ∀ θ : ℝ × ℝ,
    (∫ w, Complex.exp (Complex.I * (θ.1 * (w t 0) + θ.2 * (w t 1) : ℝ))
      ∂rawVectorLaw) =
    Complex.exp (-(Real.pi / 2 * (t : ℝ) * (|θ.1| + |θ.2|)) : ℂ))

/-- L5.10f, p.73: bounded likelihoods give finite surviving laws and one
compatible probability-space coupling, including fresh finite descendants.
Repair G7: exact marginals and countable consistency are explicit; increasing
deterministic horizons are NOT alleged to exhaust a finite lifetime.
from: E5_1, L5_10e, S07.L5_1, S07.P5_3, L5_10b, L5_10d, X_Skorokhod. -/
def L5_10f : Prop :=
  (∀ P b z, ConvergingStarts P b z → ∀ δ M : ℝ, 0 < δ → δ < M →
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∀ e : SideLengths, (e.left : ℝ) / P n ∈ Icc δ M →
        (e.right : ℝ) / P n ∈ Icc δ M →
        S03.f e.perimeter / S03.f (b n).perimeter ≤ C ∧
        |S03.f e.perimeter / S03.f (b n).perimeter -
          ((z.1 + z.2) / ((e.left : ℝ) / P n + (e.right : ℝ) / P n)) ^ 2| < ε) ∧
  LocalizedLengthConvergence ∧
  (∀ P b z, ConvergingStarts P b z → LocalCoupling P b z) ∧
  FreshFiniteCoupling ∧
  (∀ μ : (n : ℕ) → Measure (Fin n → PeelingSequence),
    (∀ n, IsProbabilityMeasure (μ n)) →
    (∀ n, (μ (n + 1)).map (fun x (i : Fin n) => x i.castSucc) = μ n) →
    ∃ Q : Measure (ℕ → PeelingSequence), IsProbabilityMeasure Q ∧
      ∀ n, Q.map (fun x (i : Fin n) => x i) = μ n)

/-- Adapter existence/measurability is proved independently of the laws.
The functions in definitions never presume these assertions.
from: elementary cadlag calculus, GMCTilings J1 Borel/evaluation theorem. -/
def U5_10_path_adapters : Prop :=
  Measurable vectorVersion ∧
  (∀ w t, vectorEval (vectorVersion w) t = w.val t) ∧
  (∀ h, Measurable (stopVector h) ∧ ∀ p t, stopVector h p t = p (min t h)) ∧
  (∀ z, Measurable (translateVector z) ∧ ∀ p t,
    vectorEval (translateVector z p) t = z + vectorEval p t) ∧
  (∀ P z, Measurable (rawSequencePath P z)) ∧
  ∀ P b, Measurable (sequencePath P b)

end CriticalFK.S08
