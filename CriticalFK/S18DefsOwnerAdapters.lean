import CriticalFK.S18DefsScale
import CriticalFK.S17DefsExtraction
import CriticalFK.S16DefsLocality
import CriticalFK.S02DefsMetric

noncomputable section
open Set MeasureTheory Filter IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.S18

/-- Use S17's representative-law convention. Equivalent law representatives
have the same almost-sure comparisons; no new extraction is constructed. -/
def comparisonOf {Ω : Type} [MeasurableSpace Ω] {O : Window} {W : ℕ → Type}
    (μ : Measure Ω) (E : ℤ → S17.PassageData Ω O W)
    (D : Ω → P02.Distance O) (ξ : ℝ) : ComparisonInput Ω O W :=
  ⟨fun _ => {μ}, E, fun _ => D, ξ⟩

theorem comparisonOf_metric {Ω : Type} [MeasurableSpace Ω] {O : Window} {W : ℕ → Type}
    (μ : Measure Ω) (E : ℤ → S17.PassageData Ω O W)
    (D : Ω → P02.Distance O) (ξ : ℝ) (r : ℤ) :
    (comparisonOf μ E D ξ).metric r = D := rfl

/-- Raw winding distribution from the SINGLE owner definition of its cost. -/
def windingLaws {Ω : Type} [MeasurableSpace Ω] {O : Window} {W : ℕ → Type}
    (μ : Measure Ω) (E : S17.PassageData Ω O W)
    (g : S15.ShellGeometry) (s : S15.Shell) : ℕ → Measure ℝ≥0∞ :=
  fun j => μ.map (fun ω => S17.windingCost E ω j g s)

def traversalLaws {Ω : Type} [MeasurableSpace Ω] {O : Window} {W : ℕ → Type}
    (μ : Measure Ω) (E : S17.PassageData Ω O W)
    (g : S15.ShellGeometry) (s : S15.Shell) : ℕ → Measure ℝ≥0∞ :=
  fun j => μ.map (fun ω => S17.traversalCost E ω j g s)

theorem windingLaws_zero {Ω : Type} [MeasurableSpace Ω] {O : Window} {W : ℕ → Type}
    (E : S17.PassageData Ω O W) (g : S15.ShellGeometry) (s : S15.Shell) (j : ℕ) :
    windingLaws 0 E g s j = 0 := by simp [windingLaws]

theorem traversalLaws_zero {Ω : Type} [MeasurableSpace Ω] {O : Window} {W : ℕ → Type}
    (E : S17.PassageData Ω O W) (g : S15.ShellGeometry) (s : S15.Shell) (j : ℕ) :
    traversalLaws 0 E g s j = 0 := by simp [traversalLaws]

/-- Restrict the REAL field of S16's genuine joint field/profile experiment.
The imaginary field is retained by that experiment, never newly sampled here. -/
def localRealField {Ω : Type} [MeasurableSpace Ω] {W : ℕ → Type}
    (e : S16.FieldKernelExperiment Ω W) (O : Window) (ω : Ω) : Fld O :=
  restrictField O (e.realField ω)

theorem localRealField_apply {Ω : Type} [MeasurableSpace Ω] {W : ℕ → Type}
    (e : S16.FieldKernelExperiment Ω W) (O : Window) (ω : Ω) :
    localRealField e O ω = restrictField O (e.realField ω) := rfl

/-- Explicit area-one identification, as a conclusion predicate. The full
joint state law projects to the actual ST2.Pcrit; local metrics use S02's
fixed critical normalization, with the restored three-point chart in State. -/
def SphereIdentification {Ω : Type} [MeasurableSpace Ω] {O : Window} {W : ℕ → Type}
    (x : ComparisonInput Ω O W) (state : Ω → ST2.State)
    (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric) : Prop :=
  Measurable state ∧ ∃ μ ∈ x.laws 0, IsProbabilityMeasure μ ∧
    μ.map state = (ST2.Pcrit : Measure ST2.State) ∧
    ∀ᵐ ω ∂μ, x.metric 0 ω = S02.localMetric ξ D O
      (restrictField O (ST2.localField 2 (state ω).1))

theorem sphereIdentification_projection {Ω : Type} [MeasurableSpace Ω]
    {O : Window} {W : ℕ → Type} (x : ComparisonInput Ω O W)
    (state : Ω → ST2.State) (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric)
    (h : SphereIdentification x state ξ D) :
    ∃ μ ∈ x.laws 0, IsProbabilityMeasure μ ∧
      μ.map state = (ST2.Pcrit : Measure ST2.State) := by
  obtain ⟨_, μ, hμ, hp, hm, _⟩ := h
  exact ⟨μ, hμ, hp, hm⟩

end CriticalFK.S18
