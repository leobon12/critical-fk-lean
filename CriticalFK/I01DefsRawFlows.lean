import CriticalFK.I01DefsChartReadouts
import CriticalFK.S15DefsClocks

/-! The small-energy flows are variational readers of the actual annuli.
Neither tightness nor an occupation estimate enters their selection. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.I01

def RawFlowSpec {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω)
    (F : ℕ → Ω → Measure (S15.Curve ST1.Sphere)) : Prop :=
  (∀ j, Measurable (F j)) ∧
  ∀ j ω, IsProbabilityMeasure (F j ω) ∧ F j ω (rawAnnulus x j ω).through = 1 ∧
    ∃ σ : ST1.Sphere → ℝ≥0∞, S15.IsTrafficDensity S15.roundArea (F j ω) σ ∧
      S15.energy S15.roundArea σ ≤ 2 * S15.extremalLength S15.roundArea
        (rawAnnulus x j ω).through

def finiteRawFlow {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) :
    ℕ → Ω → Measure (S15.Curve ST1.Sphere) :=
  if h : ∃ F, RawFlowSpec x F then h.choose else fun _ _ => 0

def smallMeasurement {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω)
    (ε : ℝ) (ω : Ω) (j : ℕ) : Prop :=
  (rawPrototype x).measurement j ω ≤ ENNReal.ofReal (2*(rawPrototype x).quantile ε j)

def firstSmallAfter {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω)
    (ε : ℝ) (ω : Ω) (n : ℕ) : ℕ :=
  if h : ∃ j, n ≤ j ∧ smallMeasurement x ε ω j then Nat.find h else n

def smallIndex {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω)
    (ε : ℝ) (ω : Ω) : ℕ → ℕ
  | 0 => firstSmallAfter x ε ω 0
  | n+1 => firstSmallAfter x ε ω (smallIndex x ε ω n + 1)

def smallRawFlows {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω)
    (ε : ℝ) (ω : Ω) (n : ℕ) : Measure (S15.Curve ℂ) :=
  let j := smallIndex x ε ω n
  (finiteRawFlow x j ω).map
    (fun γ => ((rawChartReaders x 32).project j ω).comp γ)

def clockedRawFlows {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω)
    (ε : ℝ) (ω : Ω) (n : ℕ) : Measure (S15.Curve ℂ) :=
  (smallRawFlows x ε ω n).map S15.retimedPath

/-- A weak cluster point of the explicitly retimed flows. The selection
contains no density, finite-variation or absolute-continuity conclusion. -/
def RawFlowCluster {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω)
    (ε : ℝ) (ω : Ω) (Q : Measure (S15.Curve ℂ)) : Prop :=
  ∃ r : ℕ → ℕ, StrictMono r ∧
    S09.FiniteWeakly (fun j => clockedRawFlows x ε ω (r j)) Q

def limitingRawFlow {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω)
    (ε : ℝ) (ω : Ω) : Measure (S15.Curve ℂ) :=
  if h : ∃ Q, RawFlowCluster x ε ω Q then h.choose else 0

theorem finiteRawFlow_spec {Ω : Type} [MeasurableSpace Ω]
    (x : RawSurfaceData Ω) (h : ∃ F, RawFlowSpec x F) :
    RawFlowSpec x (finiteRawFlow x) := by
  simp only [finiteRawFlow,dif_pos h]
  exact h.choose_spec

end CriticalFK.I01
