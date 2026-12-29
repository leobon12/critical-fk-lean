import CriticalFK.S01DefsCylinder

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S01

def diskWindow (z : ℂ) (r : ℝ) : Window := ⟨Metric.ball z r, Metric.isOpen_ball⟩
def diskLaw (z : ℂ) (r : ℝ) : Measure (Fld (diskWindow z r)) :=
  gffLaw (diskWindow z r) 0

def circleVariance {U : Window} (P : Measure (Fld U)) (ε : ℝ) (z : ℂ) : ℝ :=
  ∫ h, (quantumCircle h z ε) ^ 2 ∂P

def cutoffDeficit {U : Window} (P : Measure (Fld U)) (β ε : ℝ)
    (h : Fld U) (z : ℂ) : ℝ :=
  β + 2 * circleVariance P ε z - quantumCircle h z ε

def cutoffEvent {U : Window} (P : Measure (Fld U)) (β ε₀ ε : ℝ)
    (h : Fld U) (z : ℂ) : Prop :=
  (∀ δ ∈ Icc ε ε₀, 0 < cutoffDeficit P β δ h z) ∧ 1 < cutoffDeficit P β ε h z

def cutoffAdditive {U : Window} (P : Measure (Fld U)) (O : Set ℂ)
    (β ε₀ ε : ℝ) (h : Fld U) : ℝ :=
  ∫ z in O, if cutoffEvent P β ε₀ ε h z then
    Real.exp (2 * quantumCircle h z ε - 2 * circleVariance P ε z) else 0

def cutoffDerivative {U : Window} (P : Measure (Fld U)) (O : Set ℂ)
    (β ε₀ ε : ℝ) (h : Fld U) : ℝ :=
  ∫ z in O, if cutoffEvent P β ε₀ ε h z then cutoffDeficit P β ε h z *
    Real.exp (2 * quantumCircle h z ε - 2 * circleVariance P ε z) else 0

def rootedCutoffLaw {U : Window} (P : Measure (Fld U)) (O : Set ℂ)
    (β ε₀ ε : ℝ) : Measure (Fld U) :=
  P.withDensity (fun h => ENNReal.ofReal
    (cutoffDerivative P O β ε₀ ε h / ∫ g, cutoffDerivative P O β ε₀ ε g ∂P))

def UniformFirstMomentTails {Ω : Type} [MeasurableSpace Ω] {ι : Type}
    (P : Measure Ω) (f : ι → Ω → ℝ) : Prop :=
  (∀ i, Integrable (f i) P) ∧ ∀ η > 0, ∃ B > 0, ∀ i,
    ∫ ω in {ω | B < |f i ω|}, |f i ω| ∂P < η

def variationDistance {X : Type} [MeasurableSpace X] (μ ν : Measure X) : ℝ≥0∞ :=
  ⨆ (A : Set X) (_ : MeasurableSet A), edist (μ A) (ν A)

def Moment {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (s : ℝ) (X : Ω → ℝ≥0∞) : ℝ≥0∞ := ∫⁻ ω, X ω ^ s ∂P

def NearTwo (F : ℝ → Prop) : Prop :=
  ∃ γ₀ ∈ Ioo (Real.sqrt 2) 2, ∀ γ ∈ Ioo γ₀ 2, F γ

def CompactifiedConvergence {ι Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (l : Filter ι) (μ : ι → Ω → Measure ℂ)
    (ν : Ω → Measure ℂ) : Prop :=
  (∀ᶠ i in l, AEMeasurable (μ i) P ∧ ∀ᵐ ω ∂P, μ i ω univ < ⊤) ∧
  AEMeasurable ν P ∧ (∀ᵐ ω ∂P, ν ω univ < ⊤) ∧
  ∀ φ : C(ST2.Sphere, ℝ),
    TendstoInMeasure P (fun i ω => ∫ z, φ (pt z) ∂μ i ω) l
      (fun ω => ∫ z, φ (pt z) ∂ν ω)

def planeShape (γ a : ℝ) (ω : ShapeSample) : PlaneField :=
  ω.2.2 + regular ⊤ (fun z => -radialDeficit a ω (Real.log ‖z‖) -
    ST2.QGamma γ * Real.log ‖z‖)
def centeredPlaneField (γ : ℝ) (ω : ShapeSample) : PlaneField :=
  shift (planeShape γ (drift γ) ω) (-Real.log (L_gamma γ ω).toReal / γ)

def positiveFinite (x : ℝ≥0∞) : Prop := 0 < x ∧ x < ⊤

/-- Total killing time; infinity is represented in ℝ≥0∞, never coerced before restriction. -/
def killingTime (a K : ℝ) (b : MoT.HalfPath) : ℝ≥0∞ :=
  ⨅ t : {t : ℝ≥0 // K + b t - a * t = 0}, (t.val : ℝ≥0∞)

def reversedKilled (a K T : ℝ) (b : MoT.HalfPath) : C(Icc (0 : ℝ) T, ℝ) :=
  ⟨fun s => K + b ((killingTime a K b).toReal - s).toNNReal -
      a * ((killingTime a K b).toReal - s), by fun_prop⟩

def radialPath (a T : ℝ) (b : VectorPath) : C(Icc (0 : ℝ) T, ℝ) :=
  ⟨fun s => MoT.condPos 1 a b s.val.toNNReal, by
    exact (MoT.continuous_condPos 1 a b).comp (by fun_prop)⟩

def reversedLaw (a K T : ℝ) : Measure C(Icc (0 : ℝ) T, ℝ) :=
  (MoT.wiener.restrict {b | ENNReal.ofReal T < killingTime a K b ∧
    killingTime a K b < ⊤}).map (reversedKilled a K T)

def radialInf (a : ℝ) (ω : ShapeSample) (u v : ℝ) : ℝ :=
  sInf (radialDeficit a ω '' Icc u v)

def negativePair {U : Window} (h : Fld U) (ε : ℝ) (K : Set ℂ) : ℝ :=
  ∫ z in K, max 0 (quantumCircle h z ε - 2 * Real.log (1 / ε)) *
    ε ^ 2 * Real.exp (2 * quantumCircle h z ε)

def variationPair {U : Window} (h : Fld U) (ε : ℝ) (K : Set ℂ) : ℝ :=
  ∫ z in K, |2 * Real.log (1 / ε) - quantumCircle h z ε| *
    ε ^ 2 * Real.exp (2 * quantumCircle h z ε)

def TightAtZero {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ → Ω → ℝ) : Prop :=
  ∀ η > 0, ∃ C > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    P {ω | C < |X ε ω|} ≤ ENNReal.ofReal η

example : positiveFinite (1 : ℝ≥0∞) := by constructor <;> norm_num
example {U : Window} (h : Fld U) (ε : ℝ) : negativePair h ε ∅ = 0 := by
  simp [negativePair]
example (γ a : ℝ) (ω : ShapeSample) :
    planeShape γ a ω = ω.2.2 + regular ⊤ (fun z =>
      -radialDeficit a ω (Real.log ‖z‖) - ST2.QGamma γ * Real.log ‖z‖) := rfl
example (a K T : ℝ) (b : MoT.HalfPath) (s : Icc (0 : ℝ) T) :
    reversedKilled a K T b s = K + b ((killingTime a K b).toReal - s).toNNReal -
      a * ((killingTime a K b).toReal - s) := rfl

end CriticalFK.S01
