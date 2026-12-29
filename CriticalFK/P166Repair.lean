import CriticalFK.S08DefsCountable
import CriticalFK.S07DefsRecursiveLaws

/-! Definitions only, nothing is assumed or proved here. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P166
open S07 S08 F14

/-! Compatibility readers now supplied by the critical skeleton. -/
abbrev CompletedSide := S07.CompletedSide
abbrev LabelRule := S07.LabelRule
abbrev familyPaths := @S07.familyPaths
abbrev familyLaw := @S07.familyLaw
abbrev childPaths := @S07.childPaths
abbrev cutLabel := S07.cutLabel
abbrev sideLabel := S07.sideLabel
abbrev ForkContinuation := S07.ForkContinuation

/-! ### 3. Consistency of the countable family -/

/-- New text of `S08.CountableRouteConsistency`. -/
def CountableRouteConsistency_repaired : Prop :=
  ∀ z ∈ F04.positiveQuadrant,
    (∀ R, LengthOnlyProtocol R → IsProbabilityMeasure (S07.continuationLaw z 0 R) ∧
      ∀ k, ((S07.continuationLaw z 0 R).map (fun F (i : Fin (k + 1)) => F i)).map
        (fun F (i : Fin k) => F i.castSucc) =
          (S07.continuationLaw z 0 R).map (fun F (i : Fin k) => F i)) ∧
    ∀ u : ℕ → ℝ, (∀ n, 0 < u n ∧ u n < 1) → ∀ᵐ w ∂S07.signedInputLaw z 0, ∀ i j,
      S07.CompatibleBranches (S07.branchInField (S07.freshMarked w.1.1 (u i)) 0 w.2)
        (S07.branchInField (S07.freshMarked w.1.1 (u j)) 0 w.2)

/-! ### 4. Fresh starts along subsequences -/

/-- New last clause of `S08.FreshStarts`: also along subsequences. -/
def FreshStartsLast (P : ℕ → ℝ) (b : ℕ → ℕ → (ℕ → PeelingSequence) → SideLengths)
    (z : ℕ → (ℕ → S07.CornerPath) → ℝ × ℝ) : Prop :=
  ∀ i, ∀ᵐ v ∂sequentialLaw emptyCorner (fun i v => S07.cornerLaw (z i v)) i,
    ∀ ι : ℕ → ℕ, StrictMono ι → ∀ w : ℕ → ℕ → PeelingSequence,
    (∀ j < i, MarkedPreterminal (P ∘ ι) (fun n => b (ι n) j (w n)) (fun n => w n j) (v j)) →
    ConvergingStarts (P ∘ ι) (fun n => b (ι n) i (w n)) (z i v)

/-- New last clause of `S08.FreshFamilyStarts`: also along subsequences. -/
def FreshFamilyLast (k : ℕ) (P : ℕ → ℝ)
    (b : ℕ → ℕ → (ℕ → Fin k → PeelingSequence) → SideLengths)
    (r : ℕ → ℕ → (ℕ → Fin k → PeelingSequence) → Fin k → DiscreteRequest)
    (z : ℕ → (ℕ → Fin k → S07.CornerPath) → ℝ × ℝ)
    (q : ℕ → (ℕ → Fin k → S07.CornerPath) → Fin k → RealRequest) : Prop :=
  ∀ i, ∀ᵐ v ∂sequentialLaw (fun _ => emptyCorner)
      (fun i v => sameFieldFamilyLaw (z i v) (q i v)) i,
    ∀ ι : ℕ → ℕ, StrictMono ι → ∀ w : ℕ → ℕ → Fin k → PeelingSequence,
    (∀ j < i, FamilyMarked (P ∘ ι) (fun n => b (ι n) j (w n))
      (fun n => r (ι n) j (w n)) (fun n => w n j) (v j)) →
    ConvergingStarts (P ∘ ι) (fun n => b (ι n) i (w n)) (z i v) ∧
    RequestsConverge (P ∘ ι) (fun n => b (ι n) i (w n)) (z i v)
      (fun n => r (ι n) i (w n)) (q i v)

end CriticalFK.P166
