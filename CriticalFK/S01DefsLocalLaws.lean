import CriticalFK.S01DefsSampling

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S01

def cylinderLebesgue : Measure ℂ :=
  (volume.restrict (points deletedPlane)).withDensity
    (fun z => ENNReal.ofReal (‖z‖ ^ (-2 : ℝ)))

def translatedFieldLaw (P : Measure ShapeSample) (h : ShapeSample → CylinderField)
    (q : ℝ → ℝ) : Measure CylinderField :=
  (translatedLaw P q).map (fun x => translateCylinder x.2 (h x.1))

def FiniteSlabAC (P : Measure CylinderField) : Prop :=
  (∀ (u v : ℝ), u < v → ∀ ρ : Test (slabWindow u v), (∫ z : ℂ, ρ z) = 1 →
    PinnedAC P (slabWindow u v) ρ) ∧
  ∀ (m : ℕ) (V : Fin m → Window) (ρ : ∀ j, Test (V j)),
    (∀ j, IsCompact (closure (points (V j))) ∧
      closure (points (V j)) ⊆ points deletedPlane ∧ (∫ z : ℂ, ρ j z) = 1) →
    JointAC P V ρ

def positiveDistance (A B : Set ℂ) : Prop :=
  ∃ δ > 0, ∀ x ∈ A, ∀ y ∈ B, δ ≤ dist x y

/-- The domains are enlarged sampling neighborhoods. Observations may overlap
one another and use the same reference field; no independence is imposed on them. -/
def SeparatedPatches {k m : ℕ} (U : Fin k → Set ℂ) (D : Fin k → Window)
    (V : Fin m → Window) : Prop :=
  (∀ i, IsCompact (U i) ∧ U i ⊆ points (D i) ∧
    IsCompact (closure (points (D i))) ∧ closure (points (D i)) ⊆ points deletedPlane ∧
    positiveDistance (U i) (points (D i))ᶜ) ∧
  (∀ i j, i ≠ j → Disjoint (closure (points (D i))) (closure (points (D j)))) ∧
  (∀ j, IsCompact (closure (points (V j))) ∧ closure (points (V j)) ⊆ points deletedPlane) ∧
  ∀ i j, positiveDistance (closure (points (D i))) (closure (points (V j)))

def pullArea (V : Window) (f : ℂ → ℂ) (μ : Measure ℂ) : Measure ℂ :=
  (μ.restrict (f '' points V)).map (Function.invFunOn f (points V))

/-- Bounded expectation measure, so no finite first moment of critical chaos is needed. -/
def boundedMeanMeasure {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (M : Ω → Measure ℂ) (K : Set ℂ) : Measure ℂ :=
  P.bind (fun ω => (1 + M ω K)⁻¹ • (M ω).restrict K)

def sampledPlaneWindow : Window := win ({0, 1} : Set ℂ)ᶜ
def sampledPlaneLaw : Measure (Fld sampledPlaneWindow) :=
  (ST2.Pcrit : Measure ST2.State).map
    (fun s => restrictField sampledPlaneWindow (ST2.localField 2 s.1))

def subcriticalNormalizedArea (γ : ℝ) (ω : ShapeSample) : Measure ℂ :=
  (L_gamma γ ω)⁻¹ • shapeMeasure γ (drift γ) ω

def translatedObservationSampleLaw (P : Measure ShapeSample)
    (h : ShapeSample → CylinderField) (μ : ShapeSample → Measure ℂ)
    (k m : ℕ) (q : ℝ → ℝ) (V : Fin m → Window) (ρ : ∀ j, Test (V j)) :
    Measure ((∀ j, Fld (V j)) × (Fin k → ℂ)) :=
  ((translatedLaw P q).bind
    (sampleKernel k (fun x => translateArea x.2 (μ x.1)))).map
      (fun x => (jointPin V ρ (translateCylinder x.1.2 (h x.1.1)), x.2))

example (V : Window) (f : ℂ → ℂ) (μ : Measure ℂ) :
    pullArea V f μ = (μ.restrict (f '' points V)).map (Function.invFunOn f (points V)) := rfl
example (B : Set ℂ) : positiveDistance ∅ B := by
  exact ⟨1, by norm_num, fun _ h => h.elim⟩
example {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (M : Ω → Measure ℂ) :
    boundedMeanMeasure P M ∅ = 0 := by simp [boundedMeanMeasure]

end CriticalFK.S01
