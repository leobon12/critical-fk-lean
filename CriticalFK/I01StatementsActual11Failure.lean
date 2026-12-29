import CriticalFK.I01DefsMainExperiment
import CriticalFK.I01StatementsSegments
import CriticalFK.I01DefsCriticalExponent

/-! Entrance and exit of the contradiction in Section 11, on the actual balanced
disk. The bad sequence is chosen BEFORE the two cuts, the number `d` of bad
times and the shell ratio, so later constants may depend on it. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace CriticalFK.I01

/-- The constants of Section 11 in the order of p.210: the exponent `B` of the
failure probability, then the two cuts, then `d` and the shell ratio. -/
def failureScales (ξ : ℝ) (e : S19.Exponents) (B C aPlus bMinus : ℝ) (d R : ℕ) :
    S20.ScaleParameters := ⟨e, aPlus, bMinus, ξ, C, B, d, R⟩

/-- pp.181,209: if the bad-time bound with exponent `B` fails, then along one
sequence of sizes one deterministic time interval has too many bad times with
probability at least `exp(-(B+1)N)`; the sequence serves all cuts, all `d`, all `R`.
from: the definitions of `BadTimeBound`, `mainCandidates`, `diskCode` only
(deny it with A = 2, P₀ = n+2, N₀ = n+1; at most `exp(N)+1` intervals of width
`T exp(-N)` meet the lifetime, which is at most the budget; `strip ≥ 1`; the
finite prefix of the coins determines the code, `DiskEncoding`). -/
def PersistentFailureExtraction : Prop :=
  ∀ (ξ : ℝ) (e : S19.Exponents) (buffers : S19.Buffers) (B C : ℝ),
    e.Admissible ξ → buffers.Admissible → 0 < B → 0 < C →
    ¬ S19.BadTimeBound (Coloured.colouredExperiment buffers.red 1 ξ) e buffers B C →
    ∃ (s : ℕ → S20.LargeParameters) (interval : ℕ → ℕ), (∀ n, 0 < (s n).N) ∧
      ∀ (aPlus bMinus : ℝ) (d R : ℕ), e.a < aPlus → aPlus < bMinus → bMinus < e.b →
        0 < d → 2 ≤ R →
        S20.AdmissibleSequence (failureScales ξ e (B+1) C aPlus bMinus d R) s ∧
        PersistentFailure (failureScales ξ e (B+1) C aPlus bMinus d R) buffers s interval

/-- p.177 "then a > 1 much closer to 1", used p.210 "Choose a₊-1 and b-b₋ small
relative to (τ-1/4)(b-1)": there is room for the two cuts below the gain. This is
NOT a clause of `S19.Exponents.Admissible`. -/
def StartClose (e : S19.Exponents) : Prop := e.a - 1 < (e.tau - 1/4) * (e.b - 1)

/-- P11.13 in the form of a contradiction, pp.209--210: whatever the exponent `B`
of the assumed failure probability, no sequence of sizes keeps too many bad times
in one interval, for suitable cuts, `d` and `R`.
from: AddressCount_actual, E11_19_helpers (glue `NoPersistentFailure_of`, I01TopActual11). -/
def NoPersistentFailure : Prop :=
  ∀ (ξ : ℝ) (e : S19.Exponents) (buffers : S19.Buffers) (B C : ℝ),
    e.Admissible ξ → CriticalExponent ξ → StartClose e → buffers.Admissible → 0 < B → 0 < C →
    ∀ (s : ℕ → S20.LargeParameters) (interval : ℕ → ℕ), (∀ n, 0 < (s n).N) →
    ∃ (aPlus bMinus : ℝ) (d R : ℕ), e.a < aPlus ∧ aPlus < bMinus ∧ bMinus < e.b ∧
      0 < d ∧ 2 ≤ R ∧
      ¬ (S20.AdmissibleSequence (failureScales ξ e B C aPlus bMinus d R) s ∧
        PersistentFailure (failureScales ξ e B C aPlus bMinus d R) buffers s interval)

/-- P10.9 and P11.13, pp.177,209--210, for exponents with `StartClose`: the
number of bad times in every interval is small except with probability `A exp(-BN)`.
from: PersistentFailureExtraction, NoPersistentFailure (glue `BadTimeBound_close_of`).
Users of `BadTimeBound` choose `ξ` by `exists_criticalExponent` (the exponent of the critical metric,
above 1/4) and their exponents by `exists_closeExponents`. -/
def BadTimeBound_close : Prop :=
  ∀ (ξ : ℝ) (e : S19.Exponents) (c : S19.Buffers) (B C : ℝ),
    e.Admissible ξ → CriticalExponent ξ → StartClose e → c.Admissible → 0 < B → 0 < C →
    S19.BadTimeBound (Coloured.colouredExperiment c.red 1 ξ) e c B C

theorem BadTimeBound_close_of (hf : PersistentFailureExtraction)
    (hn : NoPersistentFailure) : BadTimeBound_close := by
  intro ξ e buffers B C he hξ ha hb hB hC
  by_contra h
  obtain ⟨s, interval, hN, hs⟩ := hf ξ e buffers B C he hb hB hC h
  obtain ⟨aPlus, bMinus, d, R, h1, h2, h3, hd, hR, hno⟩ :=
    hn ξ e buffers (B+1) C he hξ ha hb (by linarith) hC s interval hN
  exact hno (hs aPlus bMinus d R h1 h2 h3 hd hR)

/-- The cuts of p.210 exist: this is where `StartClose` is used. -/
theorem exists_cuts (e : S19.Exponents) (h : StartClose e) (hab : e.a < e.b) :
    ∃ aPlus bMinus : ℝ, e.a < aPlus ∧ aPlus < bMinus ∧ bMinus < e.b ∧
      (aPlus - 1) + (e.b - bMinus) < (e.tau - 1/4) * (e.b - 1) := by
  unfold StartClose at h
  obtain ⟨r, hr0, hr1, hr2⟩ : ∃ r : ℝ, 0 < r ∧ r < (e.b - e.a) / 2 ∧
      r < ((e.tau - 1/4) * (e.b - 1) - (e.a - 1)) / 2 := by
    obtain ⟨r, h0, h1⟩ := exists_between
      (show (0:ℝ) < min ((e.b - e.a) / 2) (((e.tau - 1/4) * (e.b - 1) - (e.a - 1)) / 2) from
        lt_min (by linarith) (by linarith))
    exact ⟨r, h0, h1.trans_le (min_le_left _ _), h1.trans_le (min_le_right _ _)⟩
  exact ⟨e.a + r, e.b - r, by linarith, by linarith, by linarith, by linarith⟩

/-- pp.176--177: exponents with `StartClose` and with all margins of
`S19.U10_8_parameters` exist (all are fractions of the gap `min ξ 1 - 1/4`). -/
theorem exists_closeExponents (ξ : ℝ) (hξ : 1/4 < ξ) :
    ∃ e : S19.Exponents, e.Admissible ξ ∧ StartClose e ∧
      e.rho < e.s - (e.b - 1) ∧
      e.delta < e.sigma - e.rho * (1 - e.delta / 2) ∧
      (e.rho + e.b - 1) * (1 - e.delta / 2) < e.sigma ∧
      ∃ c₂ η : ℝ, 0 < c₂ ∧ 0 < η ∧ η < e.rho - (1 - e.rho) * c₂ ∧
        1 - e.sigma - (1 - η) * (1 - e.delta) / (1 + c₂) < 0 := by
  obtain ⟨g, hg⟩ : ∃ g, g = min ξ 1 - 1/4 := ⟨_, rfl⟩
  have h0 : 0 < g := by
    rw [hg]; have : 1/4 < min ξ 1 := lt_min hξ (by norm_num)
    linarith
  have h1 : g ≤ 3/4 := by rw [hg]; have := min_le_right ξ 1; linarith
  have hm : min ξ 1 = 1/4 + g := by linarith
  have h2 : 0 < g^2 := by positivity
  have h3 : g^2 ≤ g := by nlinarith
  refine ⟨⟨1/4+g/5, 1/4+2*g/5, 1/4+3*g/5, 1/4+4*g/5, g/100, 1+g^2/10000, 1+g/1000⟩,
    ?_, ?_, ?_, ?_, ?_, g/100, g/100, by positivity, by positivity, ?_, ?_⟩
  · unfold S19.Exponents.Admissible
    rw [hm]
    simp only [lt_min_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · unfold StartClose; dsimp only; nlinarith
  · dsimp only; linarith
  · dsimp only; nlinarith
  · dsimp only; nlinarith
  · dsimp only; nlinarith
  · dsimp only
    rw [sub_neg, lt_div_iff₀ (by positivity)]
    nlinarith

end CriticalFK.I01
