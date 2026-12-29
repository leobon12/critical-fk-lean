import CriticalFK.S14StatementsVector

/-! Conditional-kernel versions are only fixed up to almost-sure equality.
The original global pool-neutrality clause is preserved for audit; use the
repaired support and theorem below. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory
namespace CriticalFK.S14

variable {X L A : Type} {V : A → Type}
  [MeasurableSpace X] [MeasurableSpace L] [Countable A]
  [∀ a, MeasurableSpace (V a)] [∀ a, StandardBorelSpace (V a)]
  [∀ a, Nonempty (V a)]

/-- T7.24 support, pp.134–135, REPAIRED for version choice. A vector measurable
from the actual full input without added pool seeds agrees with the fixed
ambient version on one common conull set. The entire countable vector has
finite conditional support, with the exact joint disintegration identity.
from: E7_1, E7_2, P7_9, L7_12, L7_18, L7_20, L7_21, L7_22, P7_23,
T7_24a, KernelVectorBorel, ConditionalIIDSupport. -/
def T7_24_support_repaired (D : ProfileExperiment X L A V) : Prop :=
  IsProbabilityMeasure D.joint ∧ StandardBorelSpace L ∧ Measurable D.localData ∧
  D.fullInputSigma ≤ ‹MeasurableSpace X› ∧
  (∃ v : X → KernelVector A V, Measurable[D.fullInputSigma] v ∧
    ∀ᵐ x ∂D.inputLaw, v x = D.vector x) ∧
  Measurable D.vector ∧ StandardBorelSpace (KernelVector A V) ∧
  D.inputLaw.map (fun x => (D.localData x, D.vector x)) =
    D.localLaw ⊗ₘ D.conditionalVector ∧
  ∀ᵐ l ∂D.localLaw, FiniteSupport (D.conditionalVector l)

/-- T7.24, pp.134–135, REPAIRED only for conditional-version neutrality.
One finite alternative for the full countable extraction/unit family and one
measurable atom tag with its exact conditional weights. Pool neutrality is
up to common almost-sure equality, as required for conditional laws.
from: E7_1, E7_2, P7_9, L7_12, L7_18, L7_20, L7_21, L7_22, P7_23, T7_24a. -/
def T7_24_repaired (D : ProfileExperiment X L A V) : Prop :=
  T7_24_support_repaired D ∧ T7_24_tag D

end CriticalFK.S14
