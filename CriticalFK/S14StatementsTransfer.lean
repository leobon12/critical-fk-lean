import CriticalFK.S14DefsComparison
import CriticalFK.S14StatementsArea

noncomputable section
open Set MeasureTheory ProbabilityTheory IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.S14

/-- Field-level resampling clause of L7.27, p.137. Use S01's exact critical
shape law, an everywhere-positive translation mixture, and the independent
auxiliary J. Refresh a lateral coefficient while retaining the old area
normalization: the slab field and J agree, and the new law is dominated by the
SPECIFIED arbitrary-area shape/constant/translation reference.
Repair R5: domination is of the full field law, not only of two scalars.
from: E2_5, P2_6, L2_7, L7_27a, L7_27b; Gaussian orthogonal decomposition. -/
def L7_27_refresh : Prop :=
  IsProbabilityMeasure unitPairFieldLaw ∧ IsProbabilityMeasure arbitraryPairFieldLaw ∧
  ∀ a b : ℝ, a < b → ∃ Q : Measure (FieldPair × FieldPair),
    IsProbabilityMeasure Q ∧ Q.map Prod.fst = unitPairFieldLaw ∧
    Q.map Prod.snd ≪ arbitraryPairFieldLaw ∧
    ∀ᵐ p ∂Q, p.1.2 = p.2.2 ∧ SlabAgreement a b p.1.1 p.2.1 ∧
      ∃ f : ℂ → ℝ, AdmissibleWeyl f ∧ HasCompactSupport f ∧ 0 ∉ tsupport f ∧
        (∀ z ∈ S01.cylinderSlab a b, f z = 0) ∧
        p.2.1 = exteriorWeyl f p.1.1

variable {X L A Marked : Type} {V : A → Type}
  [MeasurableSpace X] [MeasurableSpace L] [MeasurableSpace Marked]
  [Countable A] [∀ a, MeasurableSpace (V a)]
  [∀ a, StandardBorelSpace (V a)] [∀ a, Nonempty (V a)]

/-- Full-input lifting of L7.27, p.137. The two profile experiments use their
own supported arbitrary-area and P7.19 FIXED-VOLUME versions. A common coupling
matches actual local fields/pools and the entire local kernel vector; its second
marginal is dominated by the arbitrary-area FULL-input law, including complement,
loop selection and finitely relevant sources.
from: L7_27_refresh, P7_19, L7_26. -/
def L7_27_coupling (D : AreaTransferProblem X L A Marked V) : Prop :=
  D.slabLeft < D.slabRight →
  IsProbabilityMeasure D.unit.joint ∧ IsProbabilityMeasure D.arbitrary.joint ∧
  Measurable D.unit.localData ∧ Measurable D.arbitrary.localData ∧
  Measurable D.unit.vector ∧ Measurable D.arbitrary.vector ∧
  Measurable D.fields ∧
  D.unit.inputLaw.map D.fields = unitPairFieldLaw ∧
  D.arbitrary.inputLaw.map D.fields ≪ arbitraryPairFieldLaw ∧
  ∃ Q : Measure (X × X), IsProbabilityMeasure Q ∧
    Q.map Prod.fst = D.unit.inputLaw ∧ Q.map Prod.snd ≪ D.arbitrary.inputLaw ∧
    ∀ᵐ p ∂Q,
      SlabAgreement D.slabLeft D.slabRight (D.fields p.1).1 (D.fields p.2).1 ∧
      (D.fields p.1).2 = (D.fields p.2).2 ∧
      D.unit.localData p.1 = D.arbitrary.localData p.2 ∧
      D.unit.vector p.1 = D.arbitrary.vector p.2

/-- Local assertion clause of L7.27. This is a statement ONLY about the
local fields and local evaluated profile kernels. The global event {area≠1}
is not in this local sigma algebra merely because it is an arbitrary-area event.
from: L7_27_coupling; preservation of null sets by measurable pushforward. -/
def L7_27_local (D : AreaTransferProblem X L A Marked V) : Prop :=
  D.slabLeft < D.slabRight →
  ∀ E : Set (L × KernelVector A V), MeasurableSet E →
    (∀ᵐ x ∂D.arbitrary.inputLaw, (D.arbitrary.localData x, D.arbitrary.vector x) ∈ E) →
    ∀ᵐ x ∂D.unit.inputLaw, (D.unit.localData x, D.unit.vector x) ∈ E

/-- Area-mark/three-point clause of L7.27, p.137. The mark kernel is the actual
area-sampling and ST2 normalization operation. `markedLocal` and `markedVector`
are its covariant local readouts, not arbitrary full-input events.
The separate clause exposes the mark/covariance obligation rather than treating
it as a consequence of a scalar coefficient density.
from: P2_6, P7_19, L7_26, L7_27_local; area-mark disintegration. -/
def L7_27_marked (D : AreaTransferProblem X L A Marked V) : Prop :=
  D.slabLeft < D.slabRight → IsMarkovKernel D.areaMarks ∧
    Measurable D.markedLocal ∧ Measurable D.markedVector ∧
    ∀ E : Set (L × KernelVector A V), MeasurableSet E →
      (∀ᵐ m ∂(D.areaMarks ∘ₘ D.arbitrary.inputLaw),
        (D.markedLocal m, D.markedVector m) ∈ E) →
      ∀ᵐ m ∂(D.areaMarks ∘ₘ D.unit.inputLaw),
        (D.markedLocal m, D.markedVector m) ∈ E

/-- L7.27, p.137. Supported local kernel assertions transfer from the explicit
arbitrary-area reference class to area one on compact slabs, and after area
marking/three-point normalization. No generic conditioning on area one occurs.
from: E2_5, P2_6, L2_7, P7_19, L7_26, L7_27a, L7_27b. -/
def L7_27 (D : AreaTransferProblem X L A Marked V) : Prop :=
  L7_27_local D ∧ L7_27_marked D

end CriticalFK.S14
