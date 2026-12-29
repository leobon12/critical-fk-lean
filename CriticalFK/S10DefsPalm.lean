import CriticalFK.S10DefsTraces
import CriticalFK.S10DefsCLE

/-! The preliminary sphere coupling and its COUNTING Palm measures.
All selectors are total; U6.1b proves their specifications. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.S10

def defaultWall : Wall :=
  ⟨ST3.loopOf (ContinuousMap.const _ (pt 0)), pt 0, 0⟩
instance : Inhabited Wall := ⟨defaultWall⟩

def selectedWall (S : WallSystem) (n : ℕ) : Wall := (S n).getD defaultWall
abbrev WallSample := AuxiliaryField × WallSystem
abbrev PalmSample := WallSample × Wall

def wallCampbell (Q : Measure WallSample) : Measure PalmSample :=
  Measure.sum (fun n : ℕ => (Q.restrict {x | (x.2 n).isSome}).map
    (fun x => (x, selectedWall x.2 n)))

def sideWindow (W : Wall) (s : Side) : Window := win (pt ⁻¹' W.side s)

def DirectChild (S : WallSystem) (W : Wall) (s : Side) (V : Wall) : Prop :=
  Occurs S V ∧ V.loop.trace ⊆ W.side s ∧
    ¬ ∃ X, Occurs S X ∧ X.loop ≠ V.loop ∧ X.loop.trace ⊆ W.side s ∧
      ∃ t, V.loop.trace ⊆ X.side t ∧ X.side t ⊆ W.side s

def sideCarpet (S : WallSystem) (W : Wall) (s : Side) : Region :=
  closure (W.side s) \ ⋃ V, ⋃ (_ : DirectChild S W s V),
    ⋃ t, ⋃ (_ : V.side t ⊆ W.side s), V.side t

/-- Test the product of BOTH side kernels with one common real lift.
Finite positive windows may depend on W, not on an unretained filling. -/
def SideGaussian (M : Measure PalmSample) : Prop :=
  ∀ B : Set Wall, MeasurableSet B → M (Prod.snd ⁻¹' B) < ∞ →
    ∀ φ ψ : PlaneTest,
    (∀ W ∈ B, tsupport φ ⊆ points (sideWindow W .left) ∧
      tsupport ψ ⊆ points (sideWindow W .right)) →
      (∫ x in Prod.snd ⁻¹' B,
        cis (liftAtWall x.1.1 x.2 φ + liftAtWall x.1.1 x.2 ψ) ∂M) =
      ∫ x in Prod.snd ⁻¹' B,
        charGaussian (x.2.datum .left * mass φ + x.2.datum .right * mass ψ)
          (greenCov (points (sideWindow x.2 .left)) φ φ +
            greenCov (points (sideWindow x.2 .right)) ψ ψ) ∂M

def sideLayer (x : PalmSample) (s : Side) : Layer :=
  twoValued (sideWindow x.2 s) (x.2.datum s) (2 * heightGap) (2 * heightGap)
    (restrictField (sideWindow x.2 s) (liftAtWall x.1.1 x.2))

/-- The last clause: the counted LOOPS, not only the samples, have finite windows (the
expected number of loops which separate two rational balls is finite). Sigma-finiteness
of the Campbell measure on the samples says nothing about it, and without a set of loops
of positive finite mass `SideGaussian` is empty. -/
def SidePalmPrescription (Q : Measure WallSample) : Prop :=
  SigmaFinite (wallCampbell Q) ∧
  (∀ᵐ x ∂wallCampbell Q, LiftAtWall x.1.1 x.2 (liftAtWall x.1.1 x.2)) ∧
  SideGaussian (wallCampbell Q) ∧
  (∀ᵐ x ∂wallCampbell Q, ∀ s,
    pt '' (sideLayer x s).trace = sideCarpet x.1.2 x.2 s \ {pole}) ∧
  SigmaFinite ((wallCampbell Q).map Prod.snd)

def PreliminaryCoupling (p : Bool) (Q : Measure WallSample) : Prop :=
  IsProbabilityMeasure Q ∧ Q.map Prod.fst = auxiliaryLaw ∧
  (∀ᵐ x ∂Q, ValidSystem p x.2 ∧ Enumerates x.2 (unmarked x.2)) ∧
  Measurable (fun x : WallSample => unmarked x.2) ∧
  (∃ ν : ProbabilityMeasure ST3.LoopCollection,
    ST3.IsWholePlaneNestedCLE4 ν ∧ Q.map (fun x => unmarked x.2) = (ν : Measure _)) ∧
  SidePalmPrescription Q

/-- The loop, whether infinity lies on its left, and the level. -/
def wallCode (W : Wall) : ST3.Loop × Bool × ℤ :=
  (W.loop, decide (pole ∈ W.left), W.level)

/-- Invariance of the counted wall codes under the two field symmetries. -/
def FairWalls (Q : Measure WallSample) : Prop :=
  let M := (wallCampbell Q).map fun x => wallCode x.2
  AEMeasurable (fun x : PalmSample => wallCode x.2) (wallCampbell Q) ∧
  M.map (fun c => (c.1, c.2.1, (c.2.2 + 2) % 4)) = M ∧
  M.map (fun c => (c.1, !c.2.1, (-c.2.2) % 4)) = M

def preliminaryLaw (p : Bool) : Measure WallSample :=
  Classical.epsilon fun Q => PreliminaryCoupling p Q ∧ FairWalls Q

/-- Averaging a preliminary coupling over the four field symmetries (P644). -/
def FairExists : Prop := ∀ p : Bool, (∃ Q, PreliminaryCoupling p Q) →
  ∃ Q, PreliminaryCoupling p Q ∧ FairWalls Q

def IsWallKernel (p : Bool) (K : Kernel AuxiliaryField WallSystem) : Prop :=
  IsMarkovKernel K ∧ auxiliaryLaw.compProd K = preliminaryLaw p

def wallKernel (p : Bool) : Kernel AuxiliaryField WallSystem :=
  Classical.epsilon (IsWallKernel p)

/-- The field-conditioned counting intensity, not a probability kernel. -/
def IsLoopIntensity (p : Bool) (K : Kernel AuxiliaryField Wall) : Prop :=
  IsSFiniteKernel K ∧ auxiliaryLaw.compProd K =
    (wallCampbell (preliminaryLaw p)).map (fun x => (x.1.1, x.2))

def loopIntensity (p : Bool) : Kernel AuxiliaryField Wall :=
  Classical.epsilon (IsLoopIntensity p)

/-- Only the marked system is selected; existence of its measurable graph is
the determination theorem, not part of the object definition. The selected list
is itself admissible: `SameSystem` forgets multiplicity, so without the last clause
a list which names every wall twice would qualify. -/
def WallMapSpec (p : Bool) (F : AuxiliaryField → WallSystem) : Prop :=
  Measurable F ∧
  (∀ᵐ x ∂preliminaryLaw p, SameSystem x.2 (F x.1)) ∧
  ∀ᵐ J ∂auxiliaryLaw, ValidSystem p (F J)

def walls (p : Bool) : AuxiliaryField → WallSystem := Classical.epsilon (WallMapSpec p)

example (hF : FairExists) (p : Bool) (h : ∃ Q, PreliminaryCoupling p Q) :
    PreliminaryCoupling p (preliminaryLaw p) := (Classical.epsilon_spec (hF p h)).1
example (p : Bool) : (∃ F, WallMapSpec p F) → WallMapSpec p (walls p) :=
  Classical.epsilon_spec

end CriticalFK.S10
