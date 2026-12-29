import CriticalFK.S21DefsAuxiliary
import CriticalFK.S19DefsTree
import CriticalFK.S19StatementsAnalytic1

noncomputable section
open scoped BigOperators ENNReal Topology Classical
open MeasureTheory Filter
namespace CriticalFK.S21

/-- U11.2-RawDomination, p.199: the ORIGINAL balanced law with its complete
marked filling kernels is dominated against every nonnegative functional.
from: L3.2, L5.10, E5.1, L10.4, E10.1. Code events remain inside F. -/
def U11_2_RawDomination : Prop := ∃ C : ℝ, 0 < C ∧ ∃ p₀ : ℕ, 0 < p₀ ∧
  ∀ p : ℕ, p₀ ≤ p → ∃ R : S19.DiskRealization p, S19.RealizesBalancedDisk p R ∧
    ∀ F : F14.Word → S19.FillingState → ℝ≥0∞,
      Measurable (Function.uncurry F) →
      (∫⁻ x, F (S19.balancedSegment (R.code x)).word (R.fillings x) ∂ R.law) ≤
        ENNReal.ofReal C * ∑' w : F14.Word,
          S19.rawStoppedAtom p w * ∫⁻ ds, F w ds ∂ S19.freshFillingState (F14.children p w)

/-- U11.2-Factorial, p.199: exact fixed-coordinate factorization and the
finite union bound. Distinct indices are a finset, so a move is never paid twice.
from: E5.1, U11.2-RawDomination, U11.2-Representatives. -/
def ForcedFactorization : Prop := ∀ n : ℕ, ∀ I : Finset (Fin n),
  ∀ F : (Fin n → Fin 2 × ℤ) → ℝ≥0∞,
  rawIntegral n F = ∑' z : {i : Fin n // i ∈ I} → Fin 2 × ℤ,
    (∏ i, (1 / 2 : ℝ≥0∞) * F10.rawWeight (z i).2) *
      forcedIntegral I (fun i => if h : i ∈ I then z ⟨i, h⟩ else (0, 0)) F

/-- Ordinary union bound with the same forced masses, allowing overlaps
between specifications but never counting one index twice inside a term. -/
def FactorialUnionBound : Prop := ∀ n q : ℕ,
  ∀ (I : Fin q → Finset (Fin n)) (z : Fin q → Fin n → Fin 2 × ℤ)
    (E : Fin q → (Fin n → Fin 2 × ℤ) → Prop),
    rawIntegral n (fun w => if ∃ a, (∀ i ∈ I a, w i = z a i) ∧ E a w then 1 else 0) ≤
      ∑ a, (∏ i ∈ I a, (1 / 2 : ℝ≥0∞) * F10.rawWeight (z a i).2) *
        forcedIntegral (I a) (z a) (fun w => if E a w then 1 else 0)

/-- U11.2-Factorial, p.199: factorization plus weighted union over fixed
specifications. from: E5.1, U11.2-RawDomination, U11.2-Representatives. -/
def U11_2_Factorial : Prop := ForcedFactorization ∧ FactorialUnionBound

/-- Exponential erasure moment, also after fixing at most m forced coordinates.
Only erased residual ranges are exponentiated; forced jump sizes are not. -/
def ErasureMoment : Prop := ∀ (D R : ℕ) (M : ℝ), 0 < D → 2 ≤ R → 1 ≤ M →
  ∃ t C t₀ : ℝ, 0 < t ∧ 0 < C ∧ 1 < t₀ ∧
  ∀ (m n : ℕ) (s : Scales) (U : ℝ) (E : ErasureLayout m)
    (I : Finset (Fin n)) (z : Fin n → Fin 2 × ℤ),
    s.R = R → t₀ ≤ s.r (s.J + 1) →
    Real.log s.T ≤ M * Real.log (s.r (s.J + 1)) →
    E.gridCompatible s U n →
    (∀ j, (Finset.univ.filter fun e => E.depth e = j).card ≤ D) → I.card ≤ m →
    forcedIntegral I z (fun w => ENNReal.ofReal (Real.exp
      (t * ∑ e, erasureSize (wordPath w) (E.first e) (E.last e) (s.P (E.depth e))))) ≤
      ENNReal.ofReal (Real.exp (C * m))

/-- Uniform weighted-code tail. This general finite-family formulation retains
all forced values and their ordinary weights; no selected-code conditional law
is present. Its entropy bound is the finite-family input, not L11.2 assumed. -/
def ErasureDiscard : Prop := ∀ (D R : ℕ) (M ε A B : ℝ),
  0 < D → 2 ≤ R → 1 ≤ M → 0 < ε → 0 < A → 0 ≤ B →
  ∃ δ t₀ : ℝ, 0 < δ ∧ 1 < t₀ ∧
  ∀ (m n q : ℕ) (H : ℝ) (s : Scales) (U : ℝ)
    (E : Fin q → ErasureLayout m) (I : Fin q → Finset (Fin n))
    (z : Fin q → Fin n → Fin 2 × ℤ) (weight : Fin q → ℝ≥0∞),
    1 ≤ H → (m : ℝ) ≤ δ * H → s.R = R → t₀ ≤ s.r (s.J + 1) →
    Real.log s.T ≤ M * Real.log (s.r (s.J + 1)) →
    (∀ a, (E a).gridCompatible s U n ∧ (I a).card ≤ m ∧
      ∀ j, (Finset.univ.filter fun e => (E a).depth e = j).card ≤ D) →
    (∑ a, weight a) ≤ ENNReal.ofReal (Real.exp (B * H)) →
    (∑ a, weight a * forcedIntegral (I a) (z a) (fun w =>
      if ε * H < ((E a).totalBins s w : ℝ) then 1 else 0)) ≤
        ENNReal.ofReal (Real.exp (-A * H))

def ErasureEnumeration : Prop :=
  (∀ ε : ℝ, 0 < ε → ∀ (N : ℕ → ℝ) (m : ℕ → ℕ),
    Tendsto N atTop atTop → Tendsto (fun n => (m n : ℝ) / N n) atTop (𝓝 0) →
    ∃ η : ℕ → ℝ, UniformError η ∧ ∀ᶠ n in atTop, ∀ H : ℝ, N n ≤ H →
      (binCount (m n) ⌊ε * H⌋₊ : ℝ) ≤ Real.exp (η n * H)) ∧
  (∀ (D : ℕ) (c g : ℝ), 0 < D → 0 < c → 0 < g →
    ∃ K₀ : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ K : ℕ, K₀ ≤ K → 0 < K →
      ∀ (m φ : ℕ) (depth : Fin m → ℕ),
      (∀ e, depth e % K = φ) →
      (∀ j, (Finset.univ.filter fun e => depth e = j).card ≤ D) →
      sharingSum depth c g ≤ Real.exp (C * m))

def ForcedSpan : Prop := ∀ M : ℝ, 1 ≤ M → ∃ C : ℝ, 0 < C ∧
  ∀ (s : Scales) (i₀ i₁ : ℕ), 2 ≤ s.R → 2 ≤ s.r (s.J + 1) →
    Real.log s.T ≤ M * Real.log (s.r (s.J + 1)) → i₁ ≤ i₀ → i₀ ≤ s.J →
    (⌈s.r i₀⌉₊ : ℝ≥0∞) *
      (∑' z : ℤ, if s.P i₁ < |(z : ℝ)| then F10.rawWeight z else 0) ≤
      ENNReal.ofReal (C * Real.exp (-s.g * (i₀ - i₁ : ℕ)))

/-- from: L3.6, E5.1, L5.10, L11.2, E11.5,
U11.2-Factorial. The moment is included as the independently reusable step. -/
def L11_3 : Prop := ErasureMoment ∧ ErasureDiscard ∧ ErasureEnumeration ∧ ForcedSpan

/-- E11.6, p.200: discard the complement of sum D≤ε(N+V) with all weights
included. Set H=N+V in the quantified finite-family bound. from: L11.3. -/
def E11_6 : Prop := ErasureDiscard

/-- U11.2-AllocationDiscard, p.200: positive-power scale exceptions beat all
quadratic logarithmic entropy and every exp(-AN). from: E11.1,
D11.2-Code, L11.2. The fixed-specification exception estimate remains explicit. -/
def U11_2_AllocationDiscard : Prop :=
  ∀ (p N r : ℕ → ℝ) (mass : ℕ → ℝ≥0∞) (η c α B C : ℝ),
    0 < η → 0 < c → 0 < α → 0 ≤ B → 0 < C →
    Tendsto p atTop atTop → Tendsto N atTop atTop →
    (∀ᶠ n in atTop, (p n) ^ η ≤ r n ∧ N n ≤ C * Real.log (p n) ∧
      mass n ≤ ENNReal.ofReal (Real.exp (B * (N n) ^ 2 - c * (r n) ^ α))) →
    ∀ A : ℝ, 0 < A → ∀ᶠ n in atTop,
      mass n ≤ ENNReal.ofReal (Real.exp (-A * N n))

end CriticalFK.S21
