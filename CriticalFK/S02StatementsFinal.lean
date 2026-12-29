import CriticalFK.S02StatementsSphere
import CriticalFK.S02StatementsSigned

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S02

/-- U2.9-CLE construction input, p.27: the actual ST3 nested sphere law, with
multiplicity/nesting retained in its matching topology. Not a nonsimple CLEκ'
substitute and not an assumed abstract invariant probability.
from: X-KW-sphere, ST4.CLESpecification. -/
def CLE4SphereLaw : Prop :=
  ST3.IsWholePlaneNestedCLE4 ST3.cle4Law ∧
  (∀ ν : ProbabilityMeasure ST3.LoopCollection,
    ST3.IsWholePlaneNestedCLE4 ν → ν = ST3.cle4Law) ∧
  (∀ f : ST2.Sphere ≃ₜ ST2.Sphere, ST2.IsMobius f →
    (ST3.cle4Law : Measure ST3.LoopCollection).map (ST3.mapCollection f) =
      (ST3.cle4Law : Measure ST3.LoopCollection)) ∧
  (∀ᵐ Γ ∂(ST3.cle4Law : Measure ST3.LoopCollection), Γ.IsSimpleDisjoint) ∧
  (ST3.cle4Law : Measure ST3.LoopCollection) {ST3.emptyCollection} = 0

/-- U2.9-CLE product step, p.27: independence of the ENTIRE marked field/area
pair. Rectangle identities are the constant conditional probability kernel.
from: product measure; ST3.independentDecorationLaw. -/
def CLE4Product : Prop :=
  IsProbabilityMeasure decoratedLaw ∧
  Measurable (Prod.fst : ST2.State × ST3.LoopCollection → ST2.State) ∧
  Measurable (Prod.snd : ST2.State × ST3.LoopCollection → ST3.LoopCollection) ∧
  IndepFun (Prod.fst : ST2.State × ST3.LoopCollection → ST2.State) Prod.snd decoratedLaw ∧
  (decoratedLaw.map Prod.fst = (ST2.Pcrit : Measure ST2.State)) ∧
  (decoratedLaw.map Prod.snd = (ST3.cle4Law : Measure ST3.LoopCollection)) ∧
  ∀ A : Set ST2.State, MeasurableSet A →
    ∀ B : Set ST3.LoopCollection, MeasurableSet B →
      decoratedLaw (A ×ˢ B) = (ST2.Pcrit : Measure ST2.State) A *
        (ST3.cle4Law : Measure ST3.LoopCollection) B

/-- U2.9-CLE random-map step, p.27: any jointly measurable field-dependent
Möbius transport preserves the constant conditional law. The null event is not
intersected over all maps. This is a law identity, not samplewise invariance.
from: CLE4SphereLaw, CLE4Product, Fubini. -/
def CLE4RandomMap : Prop :=
  (∀ g : ST2.State → (ST2.Sphere ≃ₜ ST2.Sphere),
    (∀ s, ST2.IsMobius (g s)) →
    Measurable (fun sΓ : ST2.State × ST3.LoopCollection =>
      ST3.mapCollection (g sΓ.1) sΓ.2) →
    decoratedLaw.map (fun sΓ => (sΓ.1, ST3.mapCollection (g sΓ.1) sΓ.2)) = decoratedLaw) ∧
  let P := (ST2.stateAndMarks ST2.Pcrit).prod (ST3.cle4Law : Measure ST3.LoopCollection)
  AEMeasurable (fun spΓ => (spΓ.1,
    ST3.mapCollection (ST2.normalizingMap spΓ.1.2).symm spΓ.2)) P ∧
  P.map (fun spΓ => (spΓ.1,
    ST3.mapCollection (ST2.normalizingMap spΓ.1.2).symm spΓ.2)) = P

/-- U2.9-CLE, p.27: independent nested CLE4 decoration and random re-marking.
from: P2.6, P2.9, CLE4SphereLaw, CLE4Product, CLE4RandomMap. -/
def U2_9_CLE : Prop := CLE4SphereLaw ∧ CLE4Product ∧ CLE4RandomMap

/-- T1.1, pp.4 and 27: exactly ST2's complete critical-sphere law and uniqueness,
plus the independent decoration specified after the theorem. Subcritical fields
are shifted by γ⁻¹log(2(2−γ)), chaos by 1/(2(2−γ)); the limit charge is two.
There is no claim of convergence of the γ-dependent metrics.
from: P2.6, P2.9, U2_6_metric_input, P2_16, L2_18, U2_9_CLE. -/
def T1_1 : Prop :=
  (ST2.CriticalSphereLaw ST2.Pcrit ∧
    ∀ P : ST2.Law, ST2.CriticalSphereLaw P → P = ST2.Pcrit) ∧ U2_9_CLE

end CriticalFK.S02
