import CriticalFK.S01DefsLocalLaws
import CriticalFK.S01DefsPullback

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S01

/-- Empty patches are admitted without requiring a unit-mass test on an empty set. -/
theorem localAC_empty (P : Measure (Fld (⊥ : Window))) : LocalAC ⊥ P := by
  refine ⟨fun _ => ⊥, fun _ => 0, ?_, ?_⟩
  · ext x
    simp [points]
  · intro n h
    simpa [points] using h

theorem radialDeficit_zero_sample (t : ℝ) : radialDeficit 0 zeroShapeSample t = 0 := by
  simp [radialDeficit, zeroShapeSample, MoT.condPos]

theorem radialDeficit_zero_time (a : ℝ) : radialDeficit a zeroShapeSample 0 = 0 := by
  simp [radialDeficit, zeroShapeSample, MoT.condPos]

/-- The critical constant is -log(L)/2, and unit mass gives no shift. -/
theorem criticalCylinderField_total_one (ω : ShapeSample) (h : criticalTotal ω = 1) :
    criticalCylinderField ω = shift (cylinderShape 0 ω) 0 := by
  simp [criticalCylinderField, h]

/-- A normalized positive finite cylinder measure has precisely unit mass. -/
theorem normalizedCylinderArea_mass (ω : ShapeSample) (h : positiveFinite (criticalTotal ω)) :
    normalizedCylinderArea ω univ = 1 := by
  simp only [normalizedCylinderArea, Measure.smul_apply, smul_eq_mul]
  change (criticalTotal ω)⁻¹ * criticalTotal ω = 1
  exact ENNReal.inv_mul_cancel (ne_of_gt h.1) (ne_of_lt h.2)

theorem additivePair_zero_test {U : Window} (h : Fld U) (ε : ℝ) :
    additivePair h ε (fun _ => 0) = 0 := by simp [additivePair]

theorem variationPair_empty {U : Window} (h : Fld U) (ε : ℝ) :
    variationPair h ε ∅ = 0 := by simp [variationPair]

theorem empty_samples_mass {E : Type} [MeasurableSpace E] (μ : Measure E) :
    iidSamples 0 μ univ = 1 := by
  letI : ∀ i : Fin 0, IsProbabilityMeasure ((fun _ : Fin 0 => μ) i) := fun i => Fin.elim0 i
  unfold iidSamples
  exact measure_univ

/-- k=0 has no collision requirement, whereas a nonempty fixed null patch is
allowed in L2.8 because its law is restricted rather than conditioned. -/
theorem empty_tuple_injective {E : Type} (z : Fin 0 → E) : Function.Injective z := by
  intro i
  exact Fin.elim0 i

theorem nearParameter_below_two (n : ℕ) : nearParameter n < 2 := by
  unfold nearParameter
  have h : 0 < 1 / ((n : ℝ) + 2) := by positivity
  linarith

theorem translationDensity_gaussian : SmoothTranslationDensity (gaussianPDFReal 0 1) := by
  refine ⟨?_, fun x => gaussianPDFReal_pos 0 1 x (by norm_num),
    integrable_gaussianPDFReal 0 1, integral_gaussianPDFReal_eq_one 0 (by norm_num)⟩
  unfold gaussianPDFReal
  fun_prop

theorem localMeasure_zero (U : Window) : LocalMeasure U 0 := by
  constructor
  · simp
  · intro K _ _
    simp

theorem cutoffAdditive_empty {U : Window} (P : Measure (Fld U))
    (β ε₀ ε : ℝ) (h : Fld U) : cutoffAdditive P ∅ β ε₀ ε h = 0 := by
  simp [cutoffAdditive]

theorem cutoffDerivative_empty {U : Window} (P : Measure (Fld U))
    (β ε₀ ε : ℝ) (h : Fld U) : cutoffDerivative P ∅ β ε₀ ε h = 0 := by
  simp [cutoffDerivative]

theorem rootedCutoffLaw_empty {U : Window} (P : Measure (Fld U))
    (β ε₀ ε : ℝ) : rootedCutoffLaw P ∅ β ε₀ ε = 0 := by
  simp [rootedCutoffLaw, cutoffDerivative]

theorem variationDistance_self {X : Type} [MeasurableSpace X] (μ : Measure X) :
    variationDistance μ μ = 0 := by simp [variationDistance]

theorem heightIntensity_zero : heightIntensity 0 = volume := by simp [heightIntensity]

theorem powerBias_zero {Ω : Type} [MeasurableSpace Ω] (A : Ω → ℝ) (p : ℝ) :
    powerBias 0 A p = 0 := by simp [powerBias]

theorem sphereChart_south_coordinate (z : ℂ) : chartCoordinate false (pt z) = z := rfl

theorem referenceLaw_probability : IsProbabilityMeasure wholePlaneLaw := by
  unfold wholePlaneLaw
  infer_instance

end CriticalFK.S01
