import CriticalFK.I01DefsOrdinaryFields
import CriticalFK.S16StatementsLocality
import CriticalFK.S16StatementsSampling

/-! The ordinary version of the S16 kernel experiment. One offset is a full
countable spatial profile vector. Different offsets are never treated as
independent, nor is a product law for their arbitrary joint coupling assumed. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.I01

def ordinaryFieldExperiment {Ω : Type} [MeasurableSpace Ω]
    (x : OrdinaryData Ω) (ξ : ℝ) (i : ℤ) :
    S16.FieldKernelExperiment (OrdinaryFieldSample Ω) (fun _ => WalkCode) where
  law := ordinaryFieldLaw x
  realField ω := x.field ω.1
  imaginaryField ω := ω.2.1
  array ω := x.observations ξ i ω.1
  coordinate := protectedCoordinate
  protectedSet := protectedBall

def disjointProtectedBalls (s : Finset ℕ) : Prop :=
  ∀ b ∈ s, ∀ c ∈ s, b ≠ c → Disjoint (protectedBall b) (protectedBall c)

theorem ordinaryFieldExperiment_fields {Ω : Type} [MeasurableSpace Ω]
    (x : OrdinaryData Ω) (ξ : ℝ) (i : ℤ) :
    (ordinaryFieldExperiment x ξ i).fields = ordinaryFields x := rfl

theorem ordinaryFieldExperiment_array {Ω : Type} [MeasurableSpace Ω]
    (x : OrdinaryData Ω) (ξ : ℝ) (i : ℤ) (ω : OrdinaryFieldSample Ω) :
    (ordinaryFieldExperiment x ξ i).array ω = x.observations ξ i ω.1 := rfl

end CriticalFK.I01
