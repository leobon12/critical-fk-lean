import CriticalFK.P203HierarchyCoordinates
import CriticalFK.P203SignedLocalCoupling
import CriticalFK.P203Reconstruction
import CriticalFK.S43StatementsLocal

/-! Interfaces for the remaining sphere construction. These use S43's
field-defined CLE predicates directly, as requested during the ST3 switch.
No property of the old soup-defined CLE is an input. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal

namespace CriticalFK.P203
open S10 P38

abbrev UnsignedTree := ℕ → Option ST3.Loop

def unsignedTree (S : WallSystem) : UnsignedTree := fun n => (S n).map Wall.loop

def slotSign (S : WallSystem) (n : ℕ) : Bool :=
  decide ((selectedWall S n).leftPoint = pole)

/-- Signs at any finite set of occupied tree slots are fair, even after
retaining the entire unsigned tree. Events must not inspect missing slots. -/
def DiskSignFactorization : Prop :=
  ∀ U : Window, S43.BoundedDisk U → ∀ c : ℝ,
    ∀ (n : ℕ) (i : Fin n → ℕ), Function.Injective i →
    ∀ B : Set UnsignedTree, MeasurableSet B →
      (∀ h : Fld U, unsignedTree (signedDiskSystem U c h) ∈ B →
        ∀ k, (signedDiskSystem U c h (i k)).isSome) →
      ∀ ε : Fin n → Bool,
        (gffLaw U (fun _ => c)) {h |
          unsignedTree (signedDiskSystem U c h) ∈ B ∧
          ∀ k, slotSign (signedDiskSystem U c h) (i k) = ε k} =
        (1 / 2 : ℝ≥0∞) ^ n *
          (gffLaw U (fun _ => c)) {h | unsignedTree (signedDiskSystem U c h) ∈ B}

def diskBoundary (p e : Bool) : ℝ :=
  integerHeight ((if p then 1 else 0) + if e then 2 else 0)

/-- Averaging the two boundary phases removes any choice of nesting root
from the residue phase. Both branches retain their original disk field. -/
def mixedDiskSamples (p : Bool) (R : ℕ) : Measure (Fld (fieldBall R) × WallSystem) :=
  (1 / 2 : ℝ≥0∞) • ((gffLaw (fieldBall R) (fun _ => diskBoundary p false)).map
    (signedDiskSample (fieldBall R) (diskBoundary p false))) +
  (1 / 2 : ℝ≥0∞) • ((gffLaw (fieldBall R) (fun _ => diskBoundary p true)).map
    (signedDiskSample (fieldBall R) (diskBoundary p true)))

def diskLocalReadout (R n : ℕ) (x : Fld (fieldBall R) × WallSystem) :
    LocalAuxiliaryField (fieldBall n) × Measure S10.Wall :=
  (reduceField commonPeriod (restrictField (fieldBall n) x.1),
    localWallCounting (S43.disk ((n : ℝ) + 1)) x.2)

def mixedDiskLocalLaw (p : Bool) (R n : ℕ) :
    Measure (LocalAuxiliaryField (fieldBall n) × Measure S10.Wall) :=
  (mixedDiskSamples p R).map (diskLocalReadout R n)

def sphereLocalReadout (n : ℕ) (x : WallSample) :
    LocalAuxiliaryField (fieldBall n) × Measure S10.Wall :=
  (localField (fieldBall n) x.1, localWallCounting (S43.disk ((n : ℝ) + 1)) x.2)

def JointDiskCauchy : Prop :=
  ∀ (p : Bool) (n : ℕ) (ε : ℝ), 0 < ε → ∃ N : ℕ,
    ∀ R : ℕ, N ≤ R → ∀ T : ℕ, N ≤ T →
      tv (mixedDiskLocalLaw p R n) (mixedDiskLocalLaw p T n) < ε

/-- Countable local restrictions, retaining both coordinates. -/
def LocalDiskLimit (p : Bool) (Q : Measure WallSample) : Prop :=
  ∀ n : ℕ, Tendsto (fun R => tv (mixedDiskLocalLaw p R n)
    (Q.map (sphereLocalReadout n))) atTop (𝓝 0)

structure SphereGeometry (p : Bool) (Q : Measure WallSample) : Prop where
  probability : IsProbabilityMeasure Q
  field : Q.map Prod.fst = auxiliaryLaw
  valid : ∀ᵐ x ∂Q, ValidSystem p x.2
  avoids_pole : ∀ᵐ x ∂Q, ∀ W, Occurs x.2 W → pole ∉ W.loop.trace
  cle : ∃ ν : ProbabilityMeasure ST3.LoopCollection,
    S43.IsWholePlaneNestedCLE4 ν ∧ Q.map (fun x => unmarked x.2) = (ν : Measure _)

/-- Second moments on loop-only windows supply uniform integrability.
Sample-slot sigma-finiteness alone is deliberately insufficient here. -/
def CountingControl (p : Bool) (Q : Measure WallSample) : Prop :=
  SigmaFinite ((wallCampbell Q).map Prod.snd) ∧
  ∃ B : ℕ → Set S10.Wall,
    (∀ m, MeasurableSet (B m) ∧
      (∃ n : ℕ, ∀ W ∈ B m, W.loop.trace ⊆ S43.disk ((n : ℝ) + 1)) ∧
      ∃ C : ℝ≥0∞, C < ∞ ∧
        (∀ R, (∫⁻ x, ((wallCounting x.2) (B m)) ^ 2 ∂mixedDiskSamples p R) ≤ C) ∧
        (∫⁻ x, ((wallCounting x.2) (B m)) ^ 2 ∂Q) ≤ C) ∧
    ∀ W : S10.Wall, W.Valid → pole ∉ W.loop.trace → ∃ m, W ∈ B m

/-- Exact preliminary specification with the field-defined S43 predicate.
After the ST3 alias switch this is definitionally S10.PreliminaryCoupling. -/
def PreliminaryCoupling43 (p : Bool) (Q : Measure WallSample) : Prop :=
  IsProbabilityMeasure Q ∧ Q.map Prod.fst = auxiliaryLaw ∧
  (∀ᵐ x ∂Q, ValidSystem p x.2 ∧ Enumerates x.2 (unmarked x.2)) ∧
  Measurable (fun x : WallSample => unmarked x.2) ∧
  (∃ ν : ProbabilityMeasure ST3.LoopCollection,
    S43.IsWholePlaneNestedCLE4 ν ∧ Q.map (fun x => unmarked x.2) = (ν : Measure _)) ∧
  SidePalmPrescription Q

def Reconstructs (Q : Measure WallSample) : Prop :=
  ∃ R : WallSystem → AuxiliaryField, Measurable R ∧ ∀ᵐ x ∂Q, R x.2 = x.1

def KernelPrescription (Q : Measure WallSample) : Prop :=
  (∃ K : Kernel AuxiliaryField WallSystem, IsMarkovKernel K ∧ auxiliaryLaw.compProd K = Q) ∧
  ∃ K : Kernel AuxiliaryField S10.Wall, IsSFiniteKernel K ∧
    auxiliaryLaw.compProd K = (wallCampbell Q).map (fun x => (x.1.1, x.2))

/-- Selector-independent mathematical work for U6.1b. Reconstruction is
required for EVERY qualifying law, including a later fair symmetrization. -/
def U6_1b43 : Prop :=
  (∀ p : Bool, ∃ Q, PreliminaryCoupling43 p Q) ∧
  ∀ (p : Bool) (Q : Measure WallSample), PreliminaryCoupling43 p Q →
    KernelPrescription Q ∧ Reconstructs Q

end CriticalFK.P203
