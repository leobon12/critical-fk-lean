import CriticalFK.S05DefsCLE

/-! The parent CLE is retained jointly with the branch. Boundary-target tours
alone need not expose the loops inside every negative component. The joint
law is specified by its actual tour compatibility and component kernels;
existence is a separate unconditional target, never an assumed instance. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.S05

abbrev CLEBranch := Geometry × ST3.LoopCollection

def residualAt (p : CLEBranch) (s : ℝ≥0) (n : ℕ) : ST3.LoopCollection :=
  match unexploredChart (fun _ => p.1) s n with
  | none => ST3.emptyCollection
  | some f => residualLoops p.2 f

def clePast {F : Type} [MeasurableSpace F] (P : Measure F)
    (Q : Measure CLEBranch) (t : ℝ≥0) : MeasurableSpace (F × CLEBranch) :=
  ⨅ u : {u : ℝ≥0 // t < u}, nullCompletion (P.prod Q)
    (MeasurableSpace.comap (fun p : F × CLEBranch => (p.1, p.2.1))
      (MeasurableSpace.prod inferInstance (geometricPast u.val)))

def cleStopPast {F : Type} [MeasurableSpace F] (P : Measure F)
    (Q : Measure CLEBranch) (σ : F × CLEBranch → ℝ≥0) : MeasurableSpace (F × CLEBranch) :=
  MeasurableSpace.generateFrom {A | ∀ t,
    MeasurableSet[clePast P Q t] (A ∩ {p | σ p ≤ t})}

/-- A full conditional law of residual loops, not independence of embeddings.
It includes arbitrary independent initial data and every finite selection
from completed negative components and the current target component. -/
def HasComponentCLEKernel (κ : ℝ) (Q : Measure CLEBranch) : Prop :=
  ∀ (F : Type) [MeasurableSpace F] (P : Measure F), IsProbabilityMeasure P →
  ∀ σ : F × CLEBranch → ℝ≥0,
  (∀ t, MeasurableSet[clePast P Q t] {p | σ p ≤ t}) →
  (∀ᵐ p ∂P.prod Q, ZeroGap p.2.1 (σ p)) →
  ∀ n : ℕ, ∀ pick : F × CLEBranch → Fin n → ℕ,
  Measurable[cleStopPast P Q σ] pick → (∀ p, Function.Injective (pick p)) →
  ∀ G : Fin n → ST3.LoopCollection → ℝ≥0∞,
  (∀ i, Measurable (G i)) → (∀ i Γ, G i Γ ≤ 1) →
  ∀ A : Set (F × CLEBranch), MeasurableSet[cleStopPast P Q σ] A →
  (∀ p ∈ A, ∀ i, ∃ f, unexploredChart (fun _ => p.2.1) (σ p) (pick p i) = some f) →
    (∀ i, AEMeasurable (fun p => residualAt p.2 (σ p) (pick p i))
      ((P.prod Q).restrict A)) ∧
    (∫⁻ p in A, ∏ i, G i (residualAt p.2 (σ p) (pick p i)) ∂P.prod Q) =
      (P.prod Q) A * ∏ i, ∫⁻ Γ, G i Γ ∂simpleCLELaw κ

/-- The input law is specified jointly, retaining unseen loops and the
independent excursion signs. The specification itself proves no existence. -/
def CLEBranchSpecification (κ : ℝ) (Q : Measure CLEBranch) : Prop :=
  IsProbabilityMeasure Q ∧ Q.map Prod.fst = branchLaw κ ∧
  Q.map Prod.snd = simpleCLELaw κ ∧ HasComponentCLEKernel κ Q ∧
  (∀ s n, AEMeasurable (fun p => residualAt p s n) Q) ∧
  ∀ᵐ p ∂Q,
    (∀ n s t, p.1.excursion n = some (s, t) →
      ∃ i : ST3.Occurrence p.2,
        tourLoop (parentTrace (treeParent 0) p.1) s t = ST3.occurrenceLoop i) ∧
    ∀ s n f, unexploredChart (fun _ => p.1) s n = some f →
      ResidualSpecification p.2 f (residualAt p s n)

def cleBranchLaw (κ : ℝ) : Measure CLEBranch :=
  if h : ∃ Q, CLEBranchSpecification κ Q then h.choose else 0

/-- The initial field remains independent of the WHOLE CLE/branch pair.
Its exploration marginal is identified with pinchExplorationLaw separately. -/
def decoratedBranchExperiment (γ : ℝ) (z : Split) : Measure (MarkedD × CLEBranch) :=
  (J γ z).prod (cleBranchLaw (kappa γ))

def decoratedExplorationLaw (γ : ℝ) (z : Split) : Measure E :=
  (decoratedBranchExperiment γ z).map (fun p => pinchRun γ p.1 p.2.1)

example (κ : ℝ) (h : ¬ ∃ Q, CLEBranchSpecification κ Q) : cleBranchLaw κ = 0 := by
  simp [cleBranchLaw, h]
example (p : CLEBranch) (s : ℝ≥0) : residualAt p s 0 =
    residualLoops p.2 (componentChart (targetComponent (treeParent 0) p.1 s)) := rfl

end CriticalFK.S05
