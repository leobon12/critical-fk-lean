import CriticalFK.S18StatementsVisits
import CriticalFK.S18StatementsInterfaces
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S18

/-- U9.4b quantitative analytic repair. One uniform inverse-density second
moment gives a uniform success bound. H can be any bounded-background class;
neither its cardinality nor the later offset enters p²/K.
from: Cauchy–Schwarz; the GFF cutoff estimate is still a separate model input. -/
def U9_4b_likelihood : Prop :=
  ∀ {H Z : Type} [MeasurableSpace Z] (base : Measure Z)
    (law : H → Measure Z) (density : H → Z → ℝ≥0∞)
    (success : H → Set Z) (p K : ℝ≥0∞),
    0 < p → 0 < K → K < ∞ →
    (∀ h, IsProbabilityMeasure (law h) ∧ Measurable (density h) ∧
      MeasurableSet (success h) ∧ base = (law h).withDensity (density h) ∧
      p ≤ base (success h) ∧ ∫⁻ z, density h z ^ 2 ∂law h ≤ K) →
    ∀ h, p ^ 2 / K ≤ law h (success h)

/-- U9.4e finite-itinerary repair. A finite open cover of a compact curve
admits finite chronological blocks even with infinitely many boundary returns.
from: compactness and the Lebesgue-number lemma. -/
def U9_4e_finite_itinerary : Prop :=
  ∀ {X : Type} [MetricSpace X] (k : ℕ) (U : Fin k → Set X)
    (γ : C(unitInterval, X)), (∀ i, IsOpen (U i)) → range γ ⊆ ⋃ i, U i →
    ∃ (n : ℕ) (t : Fin (n + 1) → unitInterval) (region : Fin n → Fin k),
      0 < n ∧ StrictMono t ∧ t 0 = 0 ∧ t (Fin.last n) = 1 ∧
      ∀ i : Fin n, γ '' Icc (t i.castSucc) (t i.succ) ⊆ U (region i)

/-- U9.4e chamber passage repair: use nested open regions so the closed
middle segment lies in the larger chamber, not a raw boundary-hit list.
from: U9.4e_finite_itinerary and the three-vertex overlap graph. -/
def U9_4e_chamber : Prop :=
  ∀ {X : Type} [MetricSpace X] (U V : Fin 3 → Set X)
    (γ : C(unitInterval, X)),
    (∀ i, IsOpen (U i) ∧ IsOpen (V i) ∧ closure (U i) ⊆ V i) →
    Disjoint (V 0) (V 2) → range γ ⊆ ⋃ i, U i →
    γ 0 ∈ U 0 \ V 1 → γ 1 ∈ U 2 \ V 1 →
    ∃ s t : unitInterval, s < t ∧ γ s ∈ V 0 ∩ V 1 ∧ γ t ∈ V 2 ∩ V 1 ∧
      γ '' Icc s t ⊆ V 1

/-- U9.5b completion repair, as a general kernel theorem. The domination is
of the whole retained law; completion uses the common output conditional law.
from: monotonicity of kernel integration and the disintegration identity. -/
def U9_5b_completion : Prop :=
  ∀ {R Y : Type} [MeasurableSpace R] [MeasurableSpace Y]
    (retained outRetained : Measure R) (output : Measure Y)
    (complete : Kernel R Y) (read : Y → R) (Λ : ℝ≥0∞),
    IsMarkovKernel complete → Measurable read →
    retained ≤ Λ • outRetained → output = outRetained.bind complete →
    (∀ᵐ r ∂outRetained, ∀ᵐ y ∂complete r, read y = r) →
    retained.bind complete ≤ Λ • output

/-- E9.9 localization repair. Improved unconstrained certificates on ALL
safe local tests improve every ordered open-port instruction with strict slack.
This is an assertion about the actual retained passage reader, not an axiom
in its definition; arbitrary artificial readers need not satisfy it.
from: L9.4, L9.2 (small circuits), D9.1. -/
def E9_9_localization {Ω : Type} {O : Window} {W : ℕ → Type}
    (E : S17.PassageData Ω O W) (ω : Ω) (d : P02.Distance O) : Prop :=
  ∀ C η : ℝ, 0 < η → η < C →
    (∀ v : Witness O, v.Safe →
      ENNReal.ofReal v.A < v.length d → v.length d < ENNReal.ofReal v.A₁ →
      ENNReal.ofReal v.s₀ * v.length d < v.exit d v.p₀ →
      ENNReal.ofReal v.s₀ * v.length d < v.exit d v.p₁ →
      S17.F_U E ω v.U v.p₀ v.p₁ ≤ ENNReal.ofReal (C - η) * v.length d) →
    S17.UpperAt E d (Real.toNNReal (C - η / 2)) ω

/-- U9.5c joint version. Estimates hold under each actual input/output
kernel, on ONE high-probability input restriction uniform in entries. The
new F_U is read from the output state and remains extended-valued.
from: L9.4, L8.8, U9.5b, L2.10, E9.9; exterior marked-certificate cutting. -/
def U9_5c_joint {Ω : Type} [MeasurableSpace Ω] {O : Window} {W : ℕ → Type}
    (v : VisitInput Ω) (test : Witness O) (E : S17.PassageData Ω O W)
    (d : Ω → P02.Distance O) (T : ℕ → ℕ → Kernel Ω Ω) : Prop :=
  ∃ (ε : ℕ → ℝ) (H : ℕ → Set Ω),
    (∀ N, 0 ≤ ε N ∧ MeasurableSet (H N) ∧ MeasurableSet (v.relaxed N)) ∧
    Antitone ε ∧ Tendsto ε atTop (𝓝 0) ∧
    Tendsto (fun N => v.inputLaw (H N)ᶜ) atTop (𝓝 0) ∧
    (∀ N e, e ∈ v.entries N →
      ∀ᵐ ω ∂v.inputLaw.restrict (H N ∩ v.event ∩ v.hit N e),
      ∀ᵐ ω' ∂T N e ω,
        test.length (d ω) < ∞ ∧ test.length (d ω') < ∞ ∧
        |(test.length (d ω')).toReal - (test.length (d ω)).toReal| ≤ ε N ∧
        (∀ p ∈ ({test.p₀, test.p₁} : Set O),
          test.exit (d ω) p < ∞ ∧ test.exit (d ω') p < ∞ ∧
          |(test.exit (d ω') p).toReal - (test.exit (d ω) p).toReal| ≤ ε N) ∧
        S17.F_U E ω test.U test.p₀ test.p₁ ≤
          S17.F_U E ω' test.U test.p₀ test.p₁ + ENNReal.ofReal (ε N) ∧
        ω' ∈ v.relaxed N) ∧
    Tendsto (fun N => v.outputLaw (v.relaxed N)) atTop (𝓝 (v.inputLaw v.event))

/-- U9.5c exterior-certificate repair, before taking infima. The error is
independent of the candidate's compact protection; cuts carry additive
subbudgets. This is evaluated at the actual retained output experiment.
from: marked-subpath extraction, L8.8, L9.4, local internal modulus. -/
def U9_5c_cutting {Ω : Type} {O : Window} {W : ℕ → Type}
    (E : S17.PassageData Ω O W) (old new : Ω) (U disk : Set O)
    (p q : O) (error : ℝ≥0∞) : Prop :=
  ∀ K : Set O, IsCompact K → K ⊆ U →
    ∀ t : ℝ≥0, S17.ProtectedCertificate E new K p q t →
    (S17.F_U E old U p q ≤ t) ∨
    ∃ (x y : O) (a b : ℝ≥0∞), x ∈ disk ∧ y ∈ disk ∧ a + b ≤ t ∧
      S17.F_U E old U p x ≤ a ∧ S17.F_U E old U y q ≤ b ∧
      S17.F_U E old U x y ≤ error

end CriticalFK.S18
