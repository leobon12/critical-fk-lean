import CriticalFK.S05DefsCLE

/-! Fresh nested layers of the exploration input. `CLETreeIdentification`,
`ComponentCLEMarkov`, `CLEResidualReadout`, `CLEDecoration` are in
`S05StatementsCLECoupling`: they speak of the whole parent CLE. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.S05

/-- Fresh independent layers in positive loop interiors, p.39. Every finite
nesting address is retained. Chart transplantation uses the actual child
uniformizations; existing negative-component loops are covered by the
preceding joint conditional law. from: countable product construction. -/
def FreshNestedSpecification : Prop :=
  ∀ κ : ℝ, 8 / 3 < κ → κ < 4 →
    IsProbabilityMeasure (freshNestingLaw κ) ∧
    ∀ n : ℕ, ∀ a : Fin n → List ℕ, Function.Injective a →
      (freshNestingLaw κ).map (fun ω i => ω (a i)) =
        Measure.infinitePi (fun _ : Fin n => simpleCLELaw κ)

end CriticalFK.S05
