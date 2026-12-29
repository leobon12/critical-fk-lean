import CriticalFK.I01StatementsActual11
import CriticalFK.I01DefsActual11Events

/-! `CodeDomination_actual` in three parts, pp.198--204: every retained sample has an exact
code or too large bins; too large bins are rare; the auxiliary tests of one code cost their
bound, given the main word. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.I01

/-- A property of all frames of one ratio `R`, for all large sizes, uniformly in the
interval, the phase and the grid shift. -/
def ForFrames (c : S20.ScaleParameters)
    (Q : (s : S20.LargeParameters) → (α : ℝ) → AddressFrame c.moment → Prop) : Prop :=
  ∀ tolerance base slope : ℝ, 0 < tolerance → ∀ h : ℕ,
  ∀ (s : ℕ → S20.LargeParameters) (K : ℕ → ℕ) (η α : ℕ → ℝ), S20.AdmissibleSequence c s →
    S20.SlowStride c s K → S21.UniformError η → S21.UniformError α →
    ∀ᶠ n in atTop, ∀ interval, ∀ φ < K n, ∀ U ∈ Set.Ico 0 (s n).T,
      Q (s n) (α n) (addressFrame c (s n) interval (K n) h φ U tolerance base slope (η n))

/-- pp.198--202, deterministic: a retained sample has bins above (11.6), or proper tags, a
code in `keep` with its own bases and an exact choice (representatives, bins, shared moves,
selected tests) which occurs on it. The plan constants depend on the test constants only.
from: S21.U11_2_Representatives, S21.RepresentativeWallTransfer, S21.L11_5, S21.U11_2_Selection,
S21.EnumerationFacts, S21.D11_2_TimeNodes, S21.D11_2_Graph, S21.L11_4, AddressScaleBounds,
AddressSignedRatios. -/
def CodeExtraction_actual : Prop :=
  ∀ C c₀ : ℝ, 0 < C → 0 < c₀ → ∃ A a : ℝ, 0 < A ∧ 0 < a ∧
  ∀ (ξ : ℝ) (e : S19.Exponents) (B Cb aPlus bMinus : ℝ),
    0 < B → e.Admissible ξ → e.a < aPlus → aPlus < bMinus → bMinus < e.b → 0 < Cb →
  ∀ d : ℕ, 0 < d → ∃ R₀ : ℕ, 64 ≤ R₀ ∧ ∀ R : ℕ, R₀ ≤ R →
    let c := failureScales ξ e B Cb aPlus bMinus d R
    ForFrames c fun s α f => ∀ x ∈ retainedEvent c s f C c₀ α, x.1.main.1 = s.p →
      x ∈ f.overflowEvent ∨ ∃ w, f.Proper w ∧ ∃ δ, ∃ q ∈ (f.family w δ).keep 0, ∃ i,
        x ∈ f.chargedEvent w (actualWitness c s) C c₀ α A a δ q i

/-- (11.6), p.200: under the original law times counting measure the bins of the codes of a
sample are above `ε(N+V)` with mass at most `exp(-A₀ N)`, for every `A₀`.
from: MainRawDomination, HelperProbability, S21.L11_2, S21.U11_1_Tags, S21.L11_3,
S21.EnumerationFacts, AddressScaleBounds. -/
def BinOverflow_actual : Prop :=
  ∀ (ξ : ℝ) (e : S19.Exponents) (B Cb aPlus bMinus : ℝ),
    0 < B → e.Admissible ξ → e.a < aPlus → aPlus < bMinus → bMinus < e.b → 0 < Cb →
  ∀ d : ℕ, 0 < d → ∃ R₀ : ℕ, 64 ≤ R₀ ∧ ∀ R : ℕ, R₀ ≤ R → ∀ A₀ : ℝ,
    ForFrames (failureScales ξ e B Cb aPlus bMinus d R) fun s _ f =>
      ((helperLaw d s.p).prod Measure.count) f.overflowEvent ≤
        ENNReal.ofReal (Real.exp (-A₀ * s.N))

/-- L11.7 for the actual helpers, pp.202--204: for one exact choice the original mass of the
main event together with all charged auxiliary tests is at most a constant times the raw mass
of the main event times the auxiliary bound. The helpers run in fresh disks given the main
word; the earlier runs in the same disk are integrated out one after the other.
from: S21.L11_7, U10_3_helpers_actual, MainRawDomination, S21.U11_1_Separation,
S21.U11_1_Consumption, HelperProbability, S21.EnumerationFacts, S21.U11_2_Selection, AddressScaleBounds. -/
def ChargedCode_actual : Prop :=
  ∀ C c₀ A a : ℝ, 0 < C → 0 < c₀ → 0 < A → 0 < a →
  ∀ (ξ : ℝ) (e : S19.Exponents) (B Cb aPlus bMinus : ℝ),
    0 < B → e.Admissible ξ → e.a < aPlus → aPlus < bMinus → bMinus < e.b → 0 < Cb →
  ∀ lambda θ β : ℝ, ShellExponents lambda θ β →
  ∃ Cshell : ℝ, 0 ≤ Cshell ∧ ∀ d : ℕ, 0 < d → ∃ R₀ : ℕ, 64 ≤ R₀ ∧ ∀ R : ℕ, R₀ ≤ R →
  ∃ (Cpath : ℝ) (C₁ : ℝ≥0∞), C₁ < ∞ ∧
    let c := failureScales ξ e B Cb aPlus bMinus d R
    ForFrames c fun s α f => ∀ w, f.Proper w → ∀ δ, ∀ q ∈ (f.family w δ).keep 0, ∀ i,
      ((helperLaw d s.p).prod Measure.count)
          (f.chargedEvent w (actualWitness c s) C c₀ α A a δ q i) ≤
        C₁ * (shiftedMass ((f.family w δ).plan 0 q i) f.offset A a *
          S21.auxiliaryBound lambda (Real.log (f.family w δ).R) Cpath Cshell
            ((f.family w δ).auxiliary 0 q i).entries ((f.family w δ).auxiliary 0 q i).K)

end CriticalFK.I01
