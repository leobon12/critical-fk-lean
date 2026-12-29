import CriticalFK.S22DefsIntegrationWeights
import CriticalFK.S22StatementsForcing

noncomputable section
open MeasureTheory Filter
open scoped BigOperators ENNReal Topology Classical
namespace CriticalFK.S22

/-- Identification needed when passing between F10's finite raw integrals and
S08/S03's actual raw word law. from: E3.3, E5.1. No analytic bound is assumed. -/
def RawWeightCompatibility : Prop :=
  ∀ z : ℤ, F10.rawWeight z =
    2 * ENNReal.ofReal (S08.sideWeight S03.cStar S03.f S03.gTilde z)

/-- Normalization and the precise raw-law/integration bridge, p.204.
from: E5.1, RawWeightCompatibility. Probability is a conclusion, not a field
used to define a measure. All nonnegative tests on a finite word are measurable. -/
def RawIntegralNormalization : Prop :=
  (∑' z : ℤ, F10.rawWeight z) = 1 ∧
  (∀ n : ℕ, IsProbabilityMeasure (S08.rawWordLaw S03.cStar S03.f S03.gTilde n)) ∧
  (∀ (ι : Type) [Fintype ι] (n : ι → ℕ), shellIntegral n (fun _ => 1) = 1) ∧
  ∀ (n : ℕ) (F : (Fin n → Fin 2 × ℤ) → ℝ≥0∞),
    (∫⁻ x, F (shellEncoding x) ∂S08.rawWordLaw S03.cStar S03.f S03.gTilde n) =
      S21.rawIntegral n F

/-- Exact count-conditioning identity behind L11.8, pp.204–205. from: E5.1,
RawWeightCompatibility, RawIntegralNormalization. Stated before division by the
strictly positive binomial mass; no kernel is evaluated at a null history.
Zero-filled coordinate words have exactly the thinned words' range and endpoint. -/
def RawAllocationIdentification : Prop :=
  ∀ (n m : ℕ), m ≤ n → ∀ (y : Fin 2 → ℤ) (k : Fin 2 → ℕ),
    S08.rawWordLaw S03.cStar S03.f S03.gTilde n
      {x | ((Finset.univ : Finset (Fin n)).filter
          (fun t => (shellEncoding x t).1 = 0)).card = m ∧
        ∀ a : Fin 2,
          F10.partialSum (shellCoordinate (shellEncoding x) a 1) n = y a ∧
          F10.InRangeBin (F10.chunkScale n)
            (F10.oscillation (shellCoordinate (shellEncoding x) a 1)) (k a)} =
      (Nat.choose n m : ℝ≥0∞)*(1/2:ℝ≥0∞)^n *
        (F10.chunkMass n m (y 0) (k 0) * F10.chunkMass n (n-m) (y 1) (k 1))

/-- Disjoint upper dyadic partition, p.204. from: elementary powers of two.
The zero range belongs to bin index zero, whose printed bin value is one. -/
def DyadicBinPartition : Prop :=
  ∀ a r : ℝ, 0 < a → 0 ≤ r → ∃! k : ℕ, F10.InRangeBin a r k

/-- Restricted L11.12, pp.208–209: forward origin, no chunks, no forced moves,
and no auxiliary-charge estimate. from: E5.1, L5.10, U11.5b, U11.5c.
This exact interface is also used by S21.U11_3_OriginShell. -/
def L11_12_origin : Prop :=
  ∀ lambda θ C c M : ℝ, 0 < lambda → lambda < 1/2 → lambda < θ → θ < 1 →
    0 < C → 0 < c → 1 ≤ M →
  ∃ Cpath Cshell : ℝ, 1 ≤ Cpath ∧ 0 ≤ Cshell ∧
  ∃ R₀ : ℕ, 2 ≤ R₀ ∧ ∀ R : ℕ, R₀ ≤ R →
    ∃ t₀ : ℝ, 1 < t₀ ∧ ∀ (s : S21.Scales) (n : ℕ),
      s.R = R → t₀ ≤ s.r (s.J+1) →
      Real.log (s.r 0) ≤ M*Real.log (s.r (s.J+1)) → 2*s.T ≤ n →
      ∀ (levels : Finset ℕ) (bits : ℕ → S21.Bit) (singular : ℕ → Bool),
        (∀ j ∈ levels, j ≤ s.J) →
        S21.forwardOriginMass s levels bits singular C c n ≤
          ENNReal.ofReal (Cpath * Real.exp ((-lambda*s.g+Cshell)*levels.card))

/-- L11.12 finite weighted induction, p.208. Equality and survival are
integrated together under the unconditioned raw law. from: P11.10, L11.11,
U11.5a, U11.5d. No separate conditional-on-equalities shell law is postulated. -/
def JointLaminarBound : Prop :=
  ∀ lambda θ β A a κ : ℝ,
    0 < lambda → lambda < 1/2 → 2*lambda < θ → θ < β → β < 1 →
    0 < A → 0 < a → 0 < κ → κ ≤ 1 →
  ∃ Cs c : ℝ, 0 < Cs ∧ 0 < c ∧ ∃ R₀ : ℕ, 64 ≤ R₀ ∧
  ∀ R : ℕ, R₀ ≤ R → ∃ C₀ r₀ : ℝ, 0 < C₀ ∧ 32 ≤ r₀ ∧
  ∀ (n e k w f H : ℕ) (p : IntegrationPlan n e k w f H),
    p.scales.R = R → p.Valid r₀ κ →
    p.mass A a ≤ ENNReal.ofReal
      (Real.exp (-p.profit-p.shellProfit lambda θ+Cs*w+C₀*(k+f))) *
      p.forcedPayment θ c

/-- L11.12 summation with deterministic total gain, pp.208–209.
from: JointLaminarBound, E11.18, U11.5e, L11.3, E11.7, E11.8, E11.10.
This finite, position-dependent form retains the exact nuisance sum; the next
clause makes the uniform o(N+V) conversion explicit. It avoids treating a
random profit as a constant outside an integral. -/
def SummedLaminarBound : Prop :=
  ∀ lambda θ β A a κ : ℝ,
    0 < lambda → lambda < 1/2 → 2*lambda < θ → θ < β → β < 1 →
    0 < A → 0 < a → 0 < κ → κ ≤ 1 →
  ∃ Cs c : ℝ, 0 < Cs ∧ 0 < c ∧ ∃ R₀ : ℕ, 64 ≤ R₀ ∧
  ∀ R : ℕ, R₀ ≤ R → ∃ C₀ r₀ : ℝ, 0 < C₀ ∧ 32 ≤ r₀ ∧
  ∀ (I : Type) [Fintype I] (n e k w f H : I → ℕ)
    (p : (i : I) → IntegrationPlan (n i) (e i) (k i) (w i) (f i) (H i))
    (G V : ℝ), 0 ≤ V →
    (∀ i, (p i).scales.R = R ∧ (p i).Valid r₀ κ ∧
      G ≤ (p i).profit+(p i).shellProfit lambda θ ∧ (w i : ℝ) ≤ V/Real.log R) →
    integratedPlanSum p A a ≤ ENNReal.ofReal (Real.exp (-G+Cs*V/Real.log R)) *
      ∑ i, ENNReal.ofReal (Real.exp (C₀*(k i+f i))) * (p i).forcedPayment θ c

/-- Uniform analytic conversion of the explicit logarithmic nuisance cost.
from: U11.5e. Code-dependent V is unrestricted; empty nuisance sets give zero.
This is general arithmetic and does not assume any probabilistic statement. -/
def LaminarUniformError : Prop :=
  ∀ (C : ℝ) (N m : ℕ → ℝ), 0 ≤ C →
    (∀ n, 0 < N n ∧ 0 ≤ m n) → Tendsto N atTop atTop →
    Tendsto (fun n => m n/N n) atTop (𝓝 0) →
    ∃ ε : ℕ → ℝ, (∀ n, 0 ≤ ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ (n : ℕ) (V : ℝ), 0 ≤ V →
        C*m n + C*m n*Real.log (1+C*V/m n) ≤ ε n*(N n+V)

/-- Finite analytic package for L11.12, pp.208–209, with the restricted
acyclic origin case and summable chunk moments. from: JointLaminarBound,
SummedLaminarBound, ShellBinSummation, LaminarUniformError, L11_12_origin. -/
def LaminarFinitePackage : Prop := JointLaminarBound ∧ SummedLaminarBound ∧
  ShellBinSummation ∧ LaminarUniformError ∧ L11_12_origin

end CriticalFK.S22
