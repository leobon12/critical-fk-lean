import CriticalFK.S10StatementsPalm

/-! These are closed proposition definitions, not axioms or proved results.
HF5 and HF5b give integral identities before the arc marginal is known
to be sigma finite. HF6 supplies that separate conclusion. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set IGBlueprint
open scoped ENNReal

namespace CriticalFK.P204
open S10

/-- HF5: the component-counting identity for every non-negative Borel
test of the retained arc and complementary arm. Infinite integrals are
allowed; there is no finite-window or sigma-finiteness hypothesis. -/
def InitialArmResampling : Prop :=
  ∀ p : Bool, ∀ B : Window, CoordinateBall B →
    ∀ F : ArcData × Curve → ℝ≥0∞, Measurable F →
      (∫⁻ x, F (x.2, complementaryArm x.1.2 x.2.arc) ∂arcCampbell p B) =
        ∫⁻ x, ∫⁻ b, F (x.2, b) ∂complementaryArmLaw x.2.arc ∂arcCampbell p B

/-- HF5b: all non-negative Borel tests after a nonterminal prefix stop.
The conditioning record retains the initial arc and its stopped extension;
the future arm is the second argument of the test, never part of the record. -/
def StoppedArmResampling : Prop :=
  ∀ p : Bool, ∀ B : Window, CoordinateBall B →
    ∀ S : PrefixStop, S.Valid →
    let M := (arcCampbell p B).restrict {x | arcRemainder x ∈ S.live}
    ∀ F : (ArcData × ArcData) × Curve → ℝ≥0∞, Measurable F →
      (∫⁻ x, F (arcPrefixRecord x S,
        (arcRemainder x).after (S.cut (arcRemainder x))) ∂M) =
        ∫⁻ x, ∫⁻ b, F (arcPrefixRecord x S, b)
          ∂complementaryArmLaw (extendedArcData x S).arc ∂M

/-- The first of the two part-F inputs to the final P204 assembly. -/
def ArmResampling : Prop := InitialArmResampling ∧ StoppedArmResampling

/-- HF6: sigma-finiteness on the retained arcs, separately from the
sample measure. This is the second part-F input to the P204 assembly. -/
def ArcMarginalSigmaFinite : Prop :=
  ∀ p : Bool, ∀ B : Window, CoordinateBall B →
    SigmaFinite ((arcCampbell p B).map Prod.snd)

end CriticalFK.P204
