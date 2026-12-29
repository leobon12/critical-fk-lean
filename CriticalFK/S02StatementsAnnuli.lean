import CriticalFK.S02StatementsMetric

noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S02

/-- U2.12-UAC, p.22: the two normalized marginal restriction laws share ONE
Dirichlet reference, with exact Cameron–Martin exponent. A single scalar is
subtracted before either transformation; u outside A+ is unrestricted.
from: L2.2, E2_6, X-GFF-Markov, X-CameronMartin. -/
def U2_12_UAC : Prop :=
  ∀ (U V : Window) (f : CoordinateChange U V) (K : Set ℂ),
    IsCompact K → K ⊆ (U : Set ℂ) → ∀ M : ℝ, 0 ≤ M →
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 ≤ R ∧ ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ u : ℂ → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) u (annulusA : Set ℂ) →
        SmoothBoundModConstants (annulusPlus : Set ℂ) M u →
      ∃ c : ℝ, (∀ z ∈ (annulusPlus : Set ℂ), |u z - c| ≤ M + 1) ∧
        ∀ p ∈ K, ∀ r : ℝ, 0 < r → r < r₀ →
        ∀ E : Set (Fld annulusB), MeasurableSet E →
          let μ := gffLaw annulusA (fun _ => 0)
          let μref := (gffLaw annulusW (fun _ => 0)).map (restrictField annulusB)
          let bound := ENNReal.ofReal ε + ENNReal.ofReal (Real.exp (R ^ 2 / 2)) *
            (μref E) ^ (1 / 2 : ℝ)
          μ {h | oldAnnulusInput h (fun z => u z - c) ∈ E} ≤ bound ∧
          μ {h | newAnnulusInput h (fun z => u z - c)
            f.forward f.inverse p r ∈ E} ≤ bound

/-- U2.12-Lusin, pp.22–23: a general measurable-map transfer on Polish spaces.
The filter may index all permitted centers/additions with radius tending to
zero, so its limits include uniform convergence. This is about coupled inputs,
not merely their marginal laws. from: X-Lusin and Radon tightness. -/
def U2_12_Lusin : Prop :=
  ∀ {E F Ω ι : Type} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [PolishSpace E] [MetricSpace F] [MeasurableSpace F] [BorelSpace F]
    [PolishSpace F] [MeasurableSpace Ω],
    ∀ (l : Filter ι) (μ : Measure E), IsProbabilityMeasure μ →
    ∀ (P : ι → Measure Ω), (∀ i, IsProbabilityMeasure (P i)) →
    ∀ (X Y : ι → Ω → E) (Φ : E → F),
    (∀ i, Measurable (X i) ∧ Measurable (Y i)) → Measurable Φ →
    (∀ η : ℝ, 0 < η → ∃ τ : ℝ, 0 < τ ∧
      ∀ A : Set E, MeasurableSet A → μ A ≤ ENNReal.ofReal τ →
        ∀ i, P i {ω | X i ω ∈ A} ≤ ENNReal.ofReal η ∧
          P i {ω | Y i ω ∈ A} ≤ ENNReal.ofReal η) →
    (∀ a : ℝ, 0 < a →
      Tendsto (fun i => P i {ω | a < dist (X i ω) (Y i ω)}) l (𝓝 0)) →
    ∀ b : ℝ, 0 < b →
      Tendsto (fun i => P i {ω | b < dist (Φ (X i ω)) (Φ (Y i ω))}) l (𝓝 0)

/-- U2.12-loop-test, pp.22–23: the compact-ring loop infimum is finite, attained
and Borel on the class of finite continuous-topology length metrics. Closed
buffered ring is essential; loops need not be simple.
from: L2_10, X-ArzelaAscoli. -/
def U2_12_loop_test : Prop :=
  let T := {d : P02.Distance annulusB // P02.IsLocalLengthMetric d ∧
    ∀ x y : annulusB, d (x, y) < ⊤}
  let L : T → ℝ≥0∞ := fun d => loopCost d.1 0 1 (9 / 4) (11 / 4)
  (∀ d : T, L d < ⊤ ∧ ∃ γ : C(unitInterval, annulusB),
    RingLoop 0 1 (9 / 4) (11 / 4) γ ∧ rawLength d.1 γ = L d) ∧
  LowerSemicontinuous L ∧ Measurable L

/-- L2.12, pp.21–23: choose C, then the minimum scale, uniformly in p,r,u.
Only the sufficient local tests are claimed measurable; ambient success is
not silently declared conditionally independent. from: D2_11, E2_6,
U2_12_UAC, U2_12_Lusin, U2_12_loop_test. -/
def L2_12 : Prop :=
  IsProbabilityMeasure (gffLaw annulusA (fun _ => 0)) ∧
  GFF (gffLaw annulusA (fun _ => 0)) id (fun _ => 0) ∧
  ∀ (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
    ∀ (U V : Window) (f : CoordinateChange U V) (K : Set ℂ),
    IsCompact K → K ⊆ (U : Set ℂ) →
    ∀ δ M q : ℝ, 0 < δ → 0 ≤ M → 0 < q → q < 1 →
      ∃ C : ℝ, 1 ≤ C ∧ ∃ r₀ : ℝ, 0 < r₀ ∧
        ∀ p ∈ K, ∀ r : ℝ, 0 < r → r < r₀ →
        ∀ u : ℂ → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) u (annulusA : Set ℂ) →
        SmoothBoundModConstants (annulusPlus : Set ℂ) M u →
          MeasurableSet (annulusTestEvent (localMetric ξ D)
            f.forward f.inverse p r δ C u) ∧
          ENNReal.ofReal (1 - q) ≤ gffLaw annulusA (fun _ => 0)
            (annulusTestEvent (localMetric ξ D) f.forward f.inverse p r δ C u)

/-- Local tests really imply the original three tests, p.22. This deterministic
bridge states the exact internalization and coordinate pullback assumptions;
it does not assume another numbered theorem. from: definitions of lengths,
internal distances, crossingCost, LocalTests. -/
def LocalTestsSuffice : Prop :=
  ∀ (U : Window) (d e : P02.Distance U),
    P02.IsLocalLengthMetric d → P02.IsLocalLengthMetric e →
    ∀ δ C : ℝ, 0 < δ → 0 < C →
    ∀ (ι : annulusB → U), (∀ z, (ι z : ℂ) = (z : ℂ)) →
    ∀ (dB eB : P02.Distance annulusB),
    (∀ x y, dB (x, y) = P02.internalDistance d
      {z | (z : ℂ) ∈ (annulusB : Set ℂ)} (ι x) (ι y)) →
    (∀ x y, eB (x, y) = P02.internalDistance e
      {z | (z : ℂ) ∈ (annulusB : Set ℂ)} (ι x) (ι y)) →
    Metric.closedBall (0 : ℂ) 8 ⊆ (U : Set ℂ) →
    LocalTests dB eB id δ C → Successful d e δ C 0 1

end CriticalFK.S02
