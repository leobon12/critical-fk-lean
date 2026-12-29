import CriticalFK.S08DefsProjective

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace CriticalFK.S08

/-- Countably many targets are evaluated in the SAME disk and auxiliary field.
The sigma algebra is the countable product sigma algebra. -/
def countableSameFieldLaw (z : ℝ × ℝ) (r : ℕ → RealRequest) :
    Measure (ℕ → S07.CornerPath) :=
  (S07.signedInputLaw z 0).map fun p i =>
    let target := match r i with
      | none => p.1.2
      | some (a, u) => S04.boundaryLabel p.1.1.1.2.2 p.1.2
          ((if a = .left then -u else u) / (z.1 + z.2))
    S07.branchPath (S07.branchInField (p.1.1, target) 0 p.2)

/-- A single coupling simultaneously realizes EVERY finite target marginal.
This is a concrete conclusion for the owned route laws, not just an invocation
of an abstract projective theorem with unverified consistency hypotheses. -/
def CountableTargetCoupling : Prop :=
  ∀ P b z, ConvergingStarts P b z →
    ∀ (r : ℕ → ℕ → DiscreteRequest) (q : ℕ → RealRequest),
      (∀ k, RequestsConverge P b z (fun n (i : Fin k) => r n i) (fun i => q i)) →
      ∃ ι : ℕ → ℕ, StrictMono ι ∧
      ∃ μ : Measure ((ℕ → ℕ → PeelingSequence) × (ℕ → S07.CornerPath)),
        IsProbabilityMeasure μ ∧
        (∀ n k, μ.map (fun x (i : Fin k) => x.1 n i) =
          finiteRouteLaw (b (ι n)) (fun i => r (ι n) i)) ∧
        μ.map Prod.snd = countableSameFieldLaw z q ∧
        ∀ᵐ x ∂μ, ∀ i,
          MarkedPreterminal (P ∘ ι)
            (fun n => requestStart (b (ι n)) (r (ι n) i))
            (fun n => x.1 n i) (x.2 i)

/-- Finite projections of countably many fresh component experiments. The
requested families within each component still share their underlying field;
new components use only the permitted past-dependent kernels. -/
def CountableFreshCoupling : Prop :=
  ∀ k P b r z q, FreshFamilyStarts k P b r z q →
    ∃ ι : ℕ → ℕ, StrictMono ι ∧
    ∃ μ : Measure ((ℕ → ℕ → Fin k → PeelingSequence) × (ℕ → Fin k → S07.CornerPath)),
      IsProbabilityMeasure μ ∧
      (∀ n d, μ.map (fun x (i : Fin d) => x.1 n i) =
        (sequentialLaw (fun _ _ => none)
          (fun i w => finiteRouteLaw (b (ι n) i w) (r (ι n) i w)) d).map
            (fun w (i : Fin d) => w i)) ∧
      (∀ d, μ.map (fun x (i : Fin d) => x.2 i) =
        (sequentialLaw (fun _ => emptyCorner)
          (fun i v => sameFieldFamilyLaw (z i v) (q i v)) d).map
            (fun v (i : Fin d) => v i)) ∧
      ∀ᵐ x ∂μ, ∀ i,
        FamilyMarked (P ∘ ι) (fun n => b (ι n) i (x.1 n))
          (fun n => r (ι n) i (x.1 n)) (fun n => x.1 n i) (x.2 i)

example (z : ℝ × ℝ) : countableSameFieldLaw z (fun _ => none) =
    (S07.signedInputLaw z 0).map (fun p (_ : ℕ) =>
      S07.branchPath (S07.branchInField p.1 0 p.2)) := rfl

end CriticalFK.S08
