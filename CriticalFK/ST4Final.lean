import CriticalFK.ST4Named

/-! The final form of Theorem 1.1 after a second, critical reading: the italic
theorem of page 4 together with the validity of the integrals in the subcritical area convention. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.ST4

/-- Page 3, area convention of the subcritical spheres: for every fixed radius the circle-average
approximants are integrable against test functions away from the marks, and the tested values are
measurable. So the limit in `ST2.CircleAreaConvention` is a limit of genuine integrals and not of the
value zero which stands for a missing integral. from: ST2.SubcriticalSetupAll, ST4.SubcriticalCircleReadings. -/
def SubcriticalApproximationValidity : Prop :=
  ∀ γ : ℝ, ST2.Subcritical γ → ∀ φ : C(ℂ, ℝ), ST2.AvoidsMarks φ →
    (∀ ε : ℝ, 0 < ε →
      AEMeasurable (fun s : ST2.SubcriticalSample =>
        ∫ z : ℂ, φ z * ST2.subcriticalDensity γ (ST2.hGamma γ s) ε z)
        (ST2.subcriticalSamples γ)) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᵐ s ∂ST2.subcriticalSamples γ,
      Integrable (fun z : ℂ => φ z * ST2.subcriticalDensity γ (ST2.hGamma γ s) ε z)
        volume)

/-- Theorem 1.1 as printed in italics on page 4, with every certificate which excludes conventional
values. from: ST4.T1_1_italic, ST4.SubcriticalApproximationValidity. -/
def T1_1_final : Prop := T1_1_italic ∧ SubcriticalApproximationValidity

theorem T1_1_final_of (h : T1_1_italic) (h' : SubcriticalApproximationValidity) : T1_1_final := ⟨h, h'⟩

end CriticalFK.ST4
