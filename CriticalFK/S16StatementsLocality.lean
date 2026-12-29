import CriticalFK.S16DefsLocality

/-! The geometric assertion is indexed by the owner's fixed true extraction E.
It is deliberately not a universal theorem about arbitrary invented arrays. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S16

variable {Ω : Type} [MeasurableSpace Ω] {W : ℕ → Type}

/-- Whole-loop locality, including a finite-buffer exhaustion. `Wall` retains
sign/color, and the same whole disk is an argument of the local version.
from: P8.7, L8.2, P6.1, X-SphereCLE. -/
def WholeLoopKernelLocality (E : FieldKernelExperiment Ω W) : Prop :=
  IsProbabilityMeasure E.law →
  Measurable E.fields ∧ (∀ b, Measurable (E.output b)) ∧
  ∀ b : ℕ, IsCompact (E.protectedSet b) →
    (∀ U : Window, ∃ K : Kernel (S15.LocalPair U × S10.Wall × Bool)
      (ℕ → ℝ≥0∞ × ℝ≥0∞), IsMarkovKernel K ∧
      ∀ᵐ F ∂E.fieldLaw, ∀ wall side,
        WholeWallAround F (E.protectedSet b) U wall side →
        E.kernel b F = K (localFields U F,wall,side)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ R > (0 : ℝ),
      ENNReal.ofReal (1-ε) ≤ E.fieldLaw
        {F | ∃ wall side, WholeWallAround F (E.protectedSet b)
          (win (Metric.ball (0 : ℂ) R)) wall side})

/-- Fixed deterministic changes, on a specified typical coupling. Domination
of both marginals replaces the false “every topologically supported input”.
Only finitely many noninternal ancestor sources may be coupled by equivalence.
from: P8.7, L7.26, P6.1. -/
def SmoothKernelComparison (E : FieldKernelExperiment Ω W) : Prop :=
  IsProbabilityMeasure E.law → ∀ b : ℕ, IsCompact (E.protectedSet b) →
    ∀ f : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) f → Bornology.IsBounded (range f) →
    ConstantNear (E.protectedSet b) f 0 →
    ∀ P : Measure (PlaneField × S10.AuxiliaryField), P ≪ E.fieldLaw →
      P.map (changedFields f) ≪ E.fieldLaw →
      ∀ᵐ F ∂P, E.kernel b (changedFields f F) = E.kernel b F

/-- On a constant buffer compare h+f with h+c in COMMON graph-cost units.
No factor exp(ξc) multiplies the graph output.
from: SmoothKernelComparison, L7.26, P8.7. -/
def ConstantBufferComparison (E : FieldKernelExperiment Ω W) : Prop :=
  IsProbabilityMeasure E.law → ∀ b : ℕ, IsCompact (E.protectedSet b) →
    ∀ (f : ℂ → ℝ) (c : ℝ), ContDiff ℝ (⊤ : ℕ∞) f →
    Bornology.IsBounded (range f) → ConstantNear (E.protectedSet b) f c →
    ∀ P : Measure (PlaneField × S10.AuxiliaryField), P ≪ E.fieldLaw →
      P.map (changedFields f) ≪ E.fieldLaw →
      P.map (changedFields (fun _ => c)) ≪ E.fieldLaw →
      ∀ᵐ F ∂P, E.kernel b (changedFields f F) =
        E.kernel b (changedFields (fun _ => c) F)

/-- L8.8, pp.153–154. Protected kernels are determined by a field patch
containing a WHOLE enclosing wall disk, and agree under smooth changes zero
near the test or with the corresponding constant-buffer field.
from: WholeLoopKernelLocality, SmoothKernelComparison, ConstantBufferComparison;
P8.7, L8.2, L7.26, P6.1, X-SphereCLE.
Repairs: per-fixed-change null sets, full loop identification, finite ancestry
couplings, and unchanged deterministic cost units. -/
def L8_8 (E : FieldKernelExperiment Ω W) : Prop :=
  WholeLoopKernelLocality E ∧ SmoothKernelComparison E ∧ ConstantBufferComparison E

/-- U8.8a, p.154. Independent proposed inner constant-shift readings and
unchanged exterior readings can be retained in ONE modified-field product law.
The countable statement is equality of all finite cylinders and hence of laws.
from: L8.8, P8.7, L7.26.
This is the chosen independent product construction, not independence of two
heights in an already specified coupling. -/
def U8_8a : Prop :=
  ∀ (F Y : Type) [MeasurableSpace F] [MeasurableSpace Y] [StandardBorelSpace Y]
    (μ : Measure F) [IsProbabilityMeasure μ]
    (modified inner outer : ℕ → Kernel F Y)
    [∀ i, IsMarkovKernel (modified i)] [∀ i, IsMarkovKernel (inner i)]
    [∀ i, IsMarkovKernel (outer i)] (useInner : ℕ → Bool),
    (∀ᵐ f ∂μ, ∀ i, modified i f = if useInner i then inner i f else outer i f) →
      productReadout μ modified =
        productReadout μ (fun i => if useInner i then inner i else outer i) ∧
      (∀ᵐ f ∂μ, iIndepFun (fun i (z : ℕ → Y) => z i)
        (Measure.infinitePi (fun i => if useInner i then inner i f else outer i f))) ∧
      (productReadout μ modified).map Prod.fst = μ

end CriticalFK.S16
