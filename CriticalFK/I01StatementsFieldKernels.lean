import CriticalFK.I01DefsFieldKernels
import CriticalFK.S16StatementsLocality

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Classical
namespace CriticalFK.I01

/-- Common field extension, pp.99--104,124--128. from: S10.U6_1b,
S10.P6_1, ST3 whole-plane CLE uniqueness and standard-Borel disintegration.
The identity determines a joint law, not just two unrelated marginals. -/
def FieldCompanionExtension : Prop :=
  FieldCompanionKernelSpec fieldCompanionKernel

/-- Normalized common marginal, pp.95--97,150. from: S09.P5_18,
ST2 resampling invariance, ST3 conformal invariance. This precedes the
imaginary-field extension and contains no graph-distance conclusion. -/
def NormalizedSphereLaw : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : SpatialData Ω), IsSpatialExtraction x →
    Measurable x.target ∧ x.law.map x.target =
      (ST2.Pcrit : Measure ST2.State).prod (ST3.cle4Law : Measure ST3.LoopCollection)

/-- REPLACED by the statement L8_8_actual of I02 (the test supports are wrong for small balls); not to be proved.
Whole-loop locality, pp.152--154, actual graph arrays. from: P8_7,
L8_2,L7_26,P6_1,FieldCompanionExtension. The same field companion appears in
all three clauses of L8.8; no fresh choice is made per protected test. -/
def WholeLoopKernelLocality : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : SpatialData Ω) (T : ℕ → ℝ),
    IsCommonExtractionAt x T → ∀ h : HasFieldCompanion x,
      S16.WholeLoopKernelLocality (fieldExperiment x T h)

/-- REPLACED by the statement L8_8_actual of I02 (the test supports are wrong for small balls); not to be proved.
Smooth changes away from a protected test, pp.153--154. from:
L7_26,P8_7,WholeLoopKernelLocality. Fixed-change null sets are retained. -/
def SmoothKernelComparison : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : SpatialData Ω) (T : ℕ → ℝ),
    IsCommonExtractionAt x T → ∀ h : HasFieldCompanion x,
      S16.SmoothKernelComparison (fieldExperiment x T h)

/-- REPLACED by the statement L8_8_actual of I02 (the test supports are wrong for small balls); not to be proved.
Constant-buffer comparison in common cost units, p.154. from:
SmoothKernelComparison,L7_26,P8_7. -/
def ConstantBufferComparison : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : SpatialData Ω) (T : ℕ → ℝ),
    IsCommonExtractionAt x T → ∀ h : HasFieldCompanion x,
      S16.ConstantBufferComparison (fieldExperiment x T h)

/-- REPLACED by the statement L8_8_actual of I02 (the test supports are wrong for small balls); not to be proved.
L8.8, pp.153--154. from: WholeLoopKernelLocality,
SmoothKernelComparison,ConstantBufferComparison. -/
def L8_8 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : SpatialData Ω) (T : ℕ → ℝ),
    IsCommonExtractionAt x T → ∀ h : HasFieldCompanion x,
      S16.L8_8 (fieldExperiment x T h)

theorem L8_8_of (h₁ : WholeLoopKernelLocality) (h₂ : SmoothKernelComparison)
    (h₃ : ConstantBufferComparison) : L8_8 := by
  intro Ω m x T hx h
  exact ⟨h₁ Ω x T hx h,h₂ Ω x T hx h,h₃ Ω x T hx h⟩

end CriticalFK.I01
