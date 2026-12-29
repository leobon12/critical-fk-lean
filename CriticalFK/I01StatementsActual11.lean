import CriticalFK.I01DefsActual11Mass
import CriticalFK.I01StatementsActual10
import CriticalFK.I01StatementsActual11Failure
import CriticalFK.I01StatementsWitnessAnalysis
import CriticalFK.S20StatementsSparse
import CriticalFK.S22StatementsIntegration

/-! Section 11 (pp.197--210): closed statements for the actual codes in the
contradiction branch (task I03). Order of the constants: tests `C,c`; exponents and
cuts; `λ,θ,β`; then `d`; then `R`; then bins, grid and omission; then the sequence. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.I01

/-! ### Lemma 11.1 -/

/-- L11.1 before the sparse choice, p.198. The constants `C,c` of the tests are absolute
(they come before `d` and `R`); only the omitted number of levels may depend on them.
from: P10_13_actual, U10_3_aperture_actual, U10_3_interference_actual,
U10_3_helperTangent_actual, L10_12_passages, PassageExtractionExists, HelperRawAdmissible,
AddressSignedRatios, S21.U11_1_Separation, S21.U11_1_Consumption, L10_11, U10_3_ring. -/
def FiniteTests_actual : Prop := ∃ C c₀ : ℝ, 0 < C ∧ 0 < c₀ ∧
  ForCritical fun c buffers s interval => ∃ h : ℕ,
    S21.TypicalFiniteTests (S20.liftedLaw c (helperExperiment c buffers s interval))
      (fun n => actualWitness c (s n)) ((addressScales c s).scale c.shellRatio)
      c.aPlus c.bMinus C c₀ h

/-- The conclusion of L11.1 for one stride and one pair of errors. -/
def SparseWitnesses (C c₀ : ℝ) (c : S20.ScaleParameters) (buffers : S19.Buffers)
    (s : ℕ → S20.LargeParameters) (interval : ℕ → ℕ) (h : ℕ) (K : ℕ → ℕ) (η α : ℕ → ℝ) : Prop :=
  S21.SlowStride ((addressScales c s).scale c.shellRatio) K ∧ S21.UniformError η ∧
  S21.UniformError α ∧ (∀ n, 0 < α n) ∧
  Tendsto (fun n => ((S20.liftedLaw c (helperExperiment c buffers s interval) n).prod
      (S20.uniformOn (Finset.range (K n))))
    {z | η n * ((s n).N : ℝ) / ((S20.shellScales c (s n)).g * K n) <
      (S21.failedProbes (actualWitness c (s n) z.1) (S20.shellScales c (s n)) c.aPlus c.bMinus
        (K n) h z.2 C c₀ (α n) : ℝ)}) atTop (𝓝 0)

/-- L11.1, pp.197--198. With probability tending to one all but `o(N/L)` probes have one
finite witness for all bases, for the helpers of the same disk.
from: S20.L11_1 and S21.L11_1 (patterns), FiniteTests_actual, SparseWitnessExtraction,
AddressScaleAdmissible, HelperLiftProbability (glue `L11_1_actual_of`). -/
def L11_1_actual : Prop := ∃ C c₀ : ℝ, 0 < C ∧ 0 < c₀ ∧
  ForCritical fun c buffers s interval => ∃ (h : ℕ) (K : ℕ → ℕ) (η α : ℕ → ℝ),
    SparseWitnesses C c₀ c buffers s interval h K η α

/-- The conditioned law with its bad times is a probability measure.
from: HelperProbability, the event has positive probability by `PersistentFailure`. -/
def HelperLiftProbability : Prop := ForFailure fun c buffers s interval =>
  ∀ n, IsProbabilityMeasure (S20.liftedLaw c (helperExperiment c buffers s interval) n)

/-- L11.1 in the form of Section 10, with the origin displacement `o(P)` and the count of
the remaining tags. from: S20.L11_1 (pattern), L11_1_actual, S20.L11_1_tags (the two
records of the same readings, `actualSparseHelper`). -/
def L11_1_sparse_actual : Prop := ForCritical fun c buffers s interval =>
  S20.L11_1 (actualSparseSystem c buffers s interval)

/-! ### Lemma 11.12, (11.20), (11.21) -/

/-- L11.12 for one plan, p.208, with any offset between the two ends. The proof is that of
`S22.JointLaminarBound`: the density bound P11.10 is uniform in all shifts.
from: S22.P11_10, S22.L11_11, S22.U11_5a, S22.U11_5d. -/
def JointLaminarBound_shifted : Prop :=
  ∀ lambda θ β A a κ : ℝ,
    0 < lambda → lambda < 1/2 → 2*lambda < θ → θ < β → β < 1 →
    0 < A → 0 < a → 0 < κ → κ ≤ 1 →
  ∃ Cs c : ℝ, 0 < Cs ∧ 0 < c ∧ ∃ R₀ : ℕ, 64 ≤ R₀ ∧
  ∀ R : ℕ, R₀ ≤ R → ∃ C₀ r₀ : ℝ, 0 < C₀ ∧ 32 ≤ r₀ ∧
  ∀ (n e k w f H : ℕ) (p : S22.IntegrationPlan n e k w f H) (ρ : ℝ),
    p.scales.R = R → p.Valid r₀ κ →
    shiftedMass p ρ A a ≤ ENNReal.ofReal
      (Real.exp (-p.profit-p.shellProfit lambda θ+Cs*w+C₀*(k+f))) * p.forcedPayment θ c

/-- L11.12 summed over exact choices, pp.208--209, with any offset.
from: JointLaminarBound_shifted (glue `SummedLaminarBound_shifted_of`). -/
def SummedLaminarBound_shifted : Prop :=
  ∀ lambda θ β A a κ : ℝ,
    0 < lambda → lambda < 1/2 → 2*lambda < θ → θ < β → β < 1 →
    0 < A → 0 < a → 0 < κ → κ ≤ 1 →
  ∃ Cs c : ℝ, 0 < Cs ∧ 0 < c ∧ ∃ R₀ : ℕ, 64 ≤ R₀ ∧
  ∀ R : ℕ, R₀ ≤ R → ∃ C₀ r₀ : ℝ, 0 < C₀ ∧ 32 ≤ r₀ ∧
  ∀ (I : Type) [Fintype I] (n e k w f H : I → ℕ)
    (p : (i : I) → S22.IntegrationPlan (n i) (e i) (k i) (w i) (f i) (H i)) (ρ G V : ℝ), 0 ≤ V →
    (∀ i, (p i).scales.R = R ∧ (p i).Valid r₀ κ ∧
      G ≤ (p i).profit+(p i).shellProfit lambda θ ∧ (w i : ℝ) ≤ V/Real.log R) →
    ∑ i, shiftedMass (p i) ρ A a ≤ ENNReal.ofReal (Real.exp (-G+Cs*V/Real.log R)) *
      ∑ i, ENNReal.ofReal (Real.exp (C₀*(k i+f i))) * (p i).forcedPayment θ c

/-- A property of all code families of one sequence, with one error sequence: for every
interval, phase and grid shift, all proper tags and all numbers of chunks, tests, moves. -/
def ForCodes (c : S20.ScaleParameters) (h : ℕ) (tolerance base slope : ℝ)
    (Q : ℝ → (f : AddressFrame c.moment) → S22.AddressFamily → Prop) : Prop :=
  ∀ (s : ℕ → S20.LargeParameters) (K : ℕ → ℕ) (η : ℕ → ℝ), S20.AdmissibleSequence c s →
    S20.SlowStride c s K → S21.UniformError η →
    ∃ err : ℕ → ℝ, S21.UniformError err ∧ ∀ᶠ n in atTop, ∀ interval, ∀ φ < K n,
      ∀ U ∈ Set.Ico 0 (s n).T,
      let f := addressFrame c (s n) interval (K n) h φ U tolerance base slope (η n)
      ∀ w, f.Proper w → ∀ δ, Q (err n) f (f.family w δ)

/-- The restrictions (11.10). -/
def ShellExponents (lambda θ β : ℝ) : Prop :=
  0 < lambda ∧ lambda < 1/2 ∧ 2*lambda < θ ∧ θ < β ∧ β < 1

/-- L11.12, pp.208--209, for the actual codes: the mass of one code, summed over its exact
representatives, bins and shared moves, is at most the exponential of minus its gain.
from: S22.L11_12 (pattern), JointLaminarBound_shifted, PlansValid_actual, PaymentSum_actual
(proved glue: `L11_12_actual_of` in I01TopActual11Gain). -/
def L11_12_actual : Prop :=
  ∀ (ξ : ℝ) (e : S19.Exponents) (B Cb aPlus bMinus lambda θ β A a : ℝ),
    0 < B → ShellExponents lambda θ β → 0 < A → 0 < a →
  ∃ Cs : ℝ, 0 < Cs ∧ ∃ R₀ : ℕ, 64 ≤ R₀ ∧ ∀ d R : ℕ, R₀ ≤ R →
  ∀ tolerance base slope : ℝ, 0 < tolerance → ∀ h : ℕ,
    ForCodes (failureScales ξ e B Cb aPlus bMinus d R) h tolerance base slope
      fun err f F => ∀ c ∈ F.keep 0,
        mainMassAt F f.offset A a 0 c ≤ ENNReal.ofReal (Real.exp
          (-F.gain lambda θ 0 c + Cs * F.V 0 c / Real.log R + err * (f.scales.N + F.V 0 c)))

/-- (11.20), p.210, for the actual codes, with the auxiliary tests. The term `2N` is not in
the text: nodes within `r(j)` of the two ends of the timeline have no complete test window
(at most two for each level, each costs at most `λg`). It is part of `CN` in (11.21).
from: S22.E11_20 (pattern), JointLaminarBound_shifted, PlansValid_actual, PaymentSum_actual,
CodeGain_actual (proved glue: `E11_20_actual_of` in I01TopActual11Gain). -/
def E11_20_actual : Prop :=
  ∀ (ξ : ℝ) (e : S19.Exponents) (B Cb aPlus bMinus lambda θ β A a Cshell : ℝ),
    0 < B → ShellExponents lambda θ β → 0 < A → 0 < a → 0 ≤ Cshell →
  ∃ Cs : ℝ, 0 < Cs ∧ ∀ d : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ R₀ : ℕ, 64 ≤ R₀ ∧ ∀ R : ℕ, R₀ ≤ R →
  ∀ tolerance base slope Cpath : ℝ, 0 < tolerance → ∀ h : ℕ,
    ForCodes (failureScales ξ e B Cb aPlus bMinus d R) h tolerance base slope
      fun err f F => ∀ c ∈ F.keep 0,
        massAt F f.offset lambda A a Cpath Cshell 0 c ≤ ENNReal.ofReal (Real.exp
          (-F.cost lambda 0 c + 2 * f.scales.N +
            C * (tolerance + (R:ℝ)⁻¹) * (f.scales.N + F.V 0 c) +
            Cs * F.V 0 c / Real.log R + err * (f.scales.N + F.V 0 c)))

/-- U11.3-TargetGain, p.202: the text defers this to (11.20); it is the same proposition.
from: S21.U11_3_TargetGain (pattern), E11_20_actual. -/
def U11_3_TargetGain_actual : Prop := E11_20_actual

/-- (11.21), p.210, for the actual codes and every total count `v`. `Cabs` precedes `d`; the
auxiliary constant `Cshell` depends on `λ,θ,β`, which are chosen after `d`; all large `R`
are allowed, because the other steps ask for large `R` too.
from: S22.E11_21 (pattern), E11_20_actual, S21.L11_2, S21.E11_9, U11_6a, S21.U11_1_Tags,
AddressScaleAdmissible. -/
def E11_21_actual : Prop :=
  ∀ (ξ : ℝ) (e : S19.Exponents) (B Cb aPlus bMinus A a slope : ℝ)
    (Cshell : ℝ → ℝ → ℝ → ℝ),
    0 < B → e.Admissible ξ → e.a < aPlus → aPlus < bMinus → bMinus < e.b →
    0 < A → 0 < a → 0 < slope → (∀ x y z, 0 ≤ Cshell x y z) →
  ∃ Cabs : ℝ, 0 < Cabs ∧ ∀ d : ℕ, 0 < d → ∀ ε' : ℝ, 0 < ε' →
  ∃ lambda θ β tolerance : ℝ, ShellExponents lambda θ β ∧ 0 < tolerance ∧
  ∃ R₀ : ℕ, 64 ≤ R₀ ∧ ∀ R : ℕ, R₀ ≤ R → ∀ base Cpath : ℝ, ∀ h : ℕ,
    ForCodes (failureScales ξ e B Cb aPlus bMinus d R) h tolerance base slope
      fun err f F => ∀ v : ℕ, let V := Real.log R * v
        countMassAt F f.offset lambda A a Cpath (Cshell lambda θ β) 0 v ≤
          ENNReal.ofReal (Real.exp (S22.addressExponent Cabs d aPlus bMinus e.b f.scales.N V +
            ε' * (f.scales.N + V) + err * (f.scales.N + V)))

/-! ### The address contradiction, pp.209--210 -/

/-- "Their probability can be made arbitrarily high": for large `R` there are a phase and a
grid shift for which the retained event has lifted probability at least 1/2. The constant
of `V/R` in (11.7) is absolute. from: S21.E11_7, L11_1_actual, HelperLiftProbability
(average over the phase and the shift, which are independent of the sample). -/
def RetainedProbability_actual : Prop := ∃ slope : ℝ, 0 < slope ∧ ∃ R₁ : ℕ,
  ∀ C c₀ : ℝ, 0 < C → 0 < c₀ → ForFailure fun c buffers s interval => R₁ ≤ c.shellRatio →
    ∃ base : ℝ, ∀ (h : ℕ) (K : ℕ → ℕ) (η α : ℕ → ℝ),
      SparseWitnesses C c₀ c buffers s interval h K η α → ∀ tolerance : ℝ,
      ∀ᶠ n in atTop, ∃ φ < K n, ∃ U ∈ Set.Ico 0 (s n).T,
        (1/2 : ℝ≥0∞) ≤ S20.liftedLaw c (helperExperiment c buffers s interval) n
          (retainedEvent c (s n) (addressFrame c (s n) (interval n) (K n) h φ U tolerance base
            slope (η n)) C c₀ (α n))

/-- "We estimate the remaining mass by summing its codes under the original law", pp.199,210.
The original law times counting measure of the retained event is at most a constant times
the total mass of all codes, except for `exp(-A₀ N)` with any `A₀` (bins above (11.6)).
The plan constants `A,a` depend on the test constants only.
from: MainRawDomination, U10_3_helpers_actual, S21.U11_2_RawDomination, S21.U11_2_Factorial,
S21.L11_3, S21.E11_6, S21.L11_5, S21.U11_2_Selection, S21.L11_7, S21.EnumerationFacts,
S21.U11_1_Separation, S21.U11_1_Consumption, HelperProbability, AddressScaleBounds. -/
def CodeDomination_actual : Prop :=
  ∀ C c₀ : ℝ, 0 < C → 0 < c₀ → ∃ A a : ℝ, 0 < A ∧ 0 < a ∧
  ∀ (ξ : ℝ) (e : S19.Exponents) (B Cb aPlus bMinus : ℝ),
    0 < B → e.Admissible ξ → e.a < aPlus → aPlus < bMinus → bMinus < e.b → 0 < Cb →
  ∀ lambda θ β : ℝ, ShellExponents lambda θ β →
  ∃ Cshell : ℝ, 0 ≤ Cshell ∧ ∀ d : ℕ, 0 < d → ∃ R₀ : ℕ, 64 ≤ R₀ ∧ ∀ R : ℕ, R₀ ≤ R →
  ∃ (Cpath : ℝ) (C₁ : ℝ≥0∞), C₁ < ∞ ∧
  ∀ tolerance base slope : ℝ, 0 < tolerance → ∀ h : ℕ,
    let c := failureScales ξ e B Cb aPlus bMinus d R
    ∀ (s : ℕ → S20.LargeParameters) (K : ℕ → ℕ) (η α : ℕ → ℝ), S20.AdmissibleSequence c s →
      S20.SlowStride c s K → S21.UniformError η → S21.UniformError α →
    ∀ A₀ : ℝ, ∀ᶠ n in atTop, ∀ interval, ∀ φ < K n, ∀ U ∈ Set.Ico 0 (s n).T,
      let f := addressFrame c (s n) interval (K n) h φ U tolerance base slope (η n)
      ((helperLaw d (s n).p).prod Measure.count) (retainedEvent c (s n) f C c₀ (α n)) ≤
        C₁ * f.totalMass lambda A a Cpath Cshell + ENNReal.ofReal (Real.exp (-A₀ * (s n).N))

/-- (11.19), p.209, for the enlarged sample: an event of lifted probability `p` has at least
the mass `p exp(dτ(b-1)N - BN)` under the original law times counting measure.
from: S22.E11_19, E11_19_actual (same proof), HelperProbability, mainBad_candidates. -/
def E11_19_helpers : Prop :=
  ∀ (c : S20.ScaleParameters) (buffers : S19.Buffers) (s : ℕ → S20.LargeParameters)
    (interval : ℕ → ℕ), S20.AdmissibleSequence c s → PersistentFailure c buffers s interval →
    ∀ n, 0 < (s n).N → ∀ p : ℝ, 0 < p → ∀ E : Set (HelperSample × (Fin c.moment → ℤ)),
      ENNReal.ofReal p ≤ S20.liftedLaw c (helperExperiment c buffers s interval) n E →
      ENNReal.ofReal (p * Real.exp (((c.moment : ℝ) * c.exponents.tau * (c.exponents.b - 1) -
        c.failureExponent) * (s n).N)) ≤ ((helperLaw c.moment (s n).p).prod Measure.count) E

/-- p.210: the largest value of (11.21) over all counts. An event of lifted probability at
least 1/2 has at most this mass. `Cabs` precedes `d`.
from: L11_1_actual, RetainedProbability_actual, CodeDomination_actual, E11_21_actual,
S21.U11_1_Tags (number of tag tables; the numbers of chunks, tests and moves are at most
`3(d+m)`, hence polynomially many; the sum over `v` converges by the term `-(V-2dbN)₊/2`). -/
def AddressCount_actual : Prop :=
  ∀ (ξ : ℝ) (e : S19.Exponents) (buffers : S19.Buffers) (B Cb aPlus bMinus : ℝ),
    e.Admissible ξ → CriticalExponent ξ → buffers.Admissible → 0 < B → 0 < Cb →
    e.a < aPlus → aPlus < bMinus → bMinus < e.b →
  ∃ Cabs : ℝ, 0 < Cabs ∧ ∀ d : ℕ, 0 < d → ∀ ε' : ℝ, 0 < ε' → ∃ R : ℕ, 2 ≤ R ∧
    let c := failureScales ξ e B Cb aPlus bMinus d R
    ∀ (s : ℕ → S20.LargeParameters) (interval : ℕ → ℕ),
      S20.AdmissibleSequence c s → PersistentFailure c buffers s interval →
      ∀ᶠ n in atTop, ∃ E : Set (HelperSample × (Fin d → ℤ)),
        (1/2 : ℝ≥0∞) ≤ S20.liftedLaw c (helperExperiment c buffers s interval) n E ∧
        ((helperLaw d (s n).p).prod Measure.count) E ≤ ENNReal.ofReal (Real.exp
          ((Cabs + d * ((aPlus - 1) + (e.b - bMinus)) + 1/4 * d * (e.b - 1) + ε') * (s n).N))

end CriticalFK.I01
