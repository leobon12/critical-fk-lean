import CriticalFK.S08DefsRoutes

/-! Finite target families use ONE reference path per fresh component.
All requests swallowed at the same fork are grouped and recursively explored
ONCE; the first request is the reference target in that child. Thus no two
requests accidentally resample the same filling or its loop orientations. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.S08
open F14

abbrev DiscreteRequest := Option Occurrence
abbrev RealRequest := Option (Side × ℝ)
instance : MeasurableSpace DiscreteRequest := ⊤
instance : DiscreteMeasurableSpace DiscreteRequest := ⟨fun _ => trivial⟩
instance : MeasurableSpace RealRequest := MeasurableSpace.comap
  (fun x : RealRequest => match x with
    | none => (false, Side.left, (0 : ℝ))
    | some (a, u) => (true, a, u)) inferInstance

def discreteForkKey (b : SideLengths) (w : PeelingSequence) : DiscreteRequest → Option (Side × ℕ)
  | none => none
  | some r => (forkData b w r.side r.height).map (fun f => (r.side, f.1))

def discreteLeader {k : ℕ} (b : SideLengths) (w : PeelingSequence)
    (r : Fin k → DiscreteRequest) (i : Fin k) : Fin k :=
  ((List.finRange k).find? (fun j => discreteForkKey b w (r j) =
    discreteForkKey b w (r i))).getD i

def childDiscreteRequests {k : ℕ} (b : SideLengths) (w : PeelingSequence)
    (r : Fin k → DiscreteRequest) (leader : Fin k) : Fin k → DiscreteRequest := fun i =>
  if discreteForkKey b w (r i) = discreteForkKey b w (r leader) then
    match r leader, r i with
    | some a, some c => if a.height = c.height then none else
      if a.height < c.height then some ⟨a.side, c.height - a.height - 1⟩
      else some ⟨a.side.other, a.height - c.height - 1⟩
    | _, _ => none
  else none

def childDiscreteStart (b : SideLengths) (w : PeelingSequence) : DiscreteRequest → SideLengths
  | none => ⟨0, 0⟩
  | some a => ((forkData b w a.side a.height).map (fun f => f.2.1)).getD ⟨0, 0⟩

def requestStart (b : SideLengths) : DiscreteRequest → SideLengths
  | none => b
  | some a => redirectStart b a.side a.height

/-- Fuel bounds the number of distinct requested targets; n+1 suffices for
n requests. Exceptional endpoint instructions stop as in `redirectSequence`. -/
def targetTreeLaw {k : ℕ} : ℕ → SideLengths → (Fin k → DiscreteRequest) →
    Measure (Fin k → PeelingSequence)
  | 0, _, _ => Measure.dirac (fun _ _ => none)
  | fuel + 1, b, r => (peelingSequenceLaw b).bind fun w =>
      (Measure.pi (fun leader : Fin k =>
        if discreteLeader b w r leader = leader ∧ (discreteForkKey b w (r leader)).isSome then
          targetTreeLaw fuel (childDiscreteStart b w (r leader)) (childDiscreteRequests b w r leader)
        else Measure.dirac (fun _ _ => none))).map fun children i =>
          match r i with
          | none => w
          | some a => redirectSequence b w (children (discreteLeader b w r i) i) a.side a.height

def finiteRouteLaw {k : ℕ} (b : SideLengths) (r : Fin k → DiscreteRequest) :
    Measure (Fin k → PeelingSequence) := targetTreeLaw (k + 1) b r

def realForkKey (v : S07.CornerPath) : RealRequest → Option (Side × ℝ≥0∞)
  | none => none
  | some (a, u) => if StrictSwallow v (continuumSide a) u then
      some (a, swallowingTime v (continuumSide a) u) else none

def realLeader {k : ℕ} (v : S07.CornerPath) (r : Fin k → RealRequest) (i : Fin k) : Fin k :=
  ((List.finRange k).find? (fun j => realForkKey v (r j) = realForkKey v (r i))).getD i

def childRealRequests {k : ℕ} (v : S07.CornerPath) (r : Fin k → RealRequest)
    (leader : Fin k) : Fin k → RealRequest := fun i =>
  if realForkKey v (r i) = realForkKey v (r leader) then
    match r leader, r i with
    | some (a, u), some (_, v) => if u = v then none else
      if u < v then some (a, v - u) else some (a.other, u - v)
    | _, _ => none
  else none

def childRealStart (v : S07.CornerPath) : RealRequest → ℝ × ℝ
  | none => (0, 0)
  | some (a, u) => forkSplit v a u

def realTargetTreeLaw {k : ℕ} : ℕ → (ℝ × ℝ) → (Fin k → RealRequest) →
    Measure (Fin k → S07.CornerPath)
  | 0, _, _ => Measure.dirac (fun _ => emptyCorner)
  | fuel + 1, z, r => (S07.cornerLaw z).bind fun v =>
      (Measure.pi (fun leader : Fin k =>
        if realLeader v r leader = leader ∧ (realForkKey v (r leader)).isSome then
          realTargetTreeLaw fuel (childRealStart v (r leader)) (childRealRequests v r leader)
        else Measure.dirac (fun _ => emptyCorner))).map fun children i =>
          match r i with
          | none => v
          | some (a, u) => redirectCorner v (children (realLeader v r i) i) a u

/-- Reference implementation in the original disk and SAME auxiliary field. -/
def sameFieldFamilyLaw {k : ℕ} (z : ℝ × ℝ) (r : Fin k → RealRequest) :
    Measure (Fin k → S07.CornerPath) :=
  (S07.signedInputLaw z 0).map fun p i =>
    let target := match r i with
      | none => p.1.2
      | some (a, u) => S04.boundaryLabel p.1.1.1.2.2 p.1.2
          ((if a = .left then -u else u) / (z.1 + z.2))
    S07.branchPath (S07.branchInField (p.1.1, target) 0 p.2)

def ValidRequests {k : ℕ} (z : ℝ × ℝ) (r : Fin k → RealRequest) : Prop :=
  ∀ i a u, r i = some (a, u) → 0 < u ∧ u < S07.coordinate (continuumSide a) z

def RequestsConverge {k : ℕ} (P : ℕ → ℝ) (b : ℕ → SideLengths) (z : ℝ × ℝ)
    (r : ℕ → Fin k → DiscreteRequest) (q : Fin k → RealRequest) : Prop :=
  ValidRequests z q ∧ ∀ i,
    (q i = none ∧ ∀ n, r n i = none) ∨
    ∃ (a : Side) (u : ℝ) (h : ℕ → ℕ), q i = some (a, u) ∧
      (∀ n, r n i = some ⟨a, h n⟩ ∧ h n < (b n).get a) ∧
      Tendsto (fun n => (h n : ℝ) / P n) atTop (𝓝 u)

def FamilyMarked {k : ℕ} (P : ℕ → ℝ) (b : ℕ → SideLengths)
    (r : ℕ → Fin k → DiscreteRequest) (w : ℕ → Fin k → PeelingSequence)
    (v : Fin k → S07.CornerPath) : Prop :=
  ∀ i, MarkedPreterminal P (fun n => requestStart (b n) (r n i)) (fun n => w n i) (v i)

/-- Finite same-source families, with all repeated fork groups sampled once. -/
def FiniteRouteCoupling : Prop :=
  ∀ k P b z, ConvergingStarts P b z →
    ∀ (r : ℕ → Fin k → DiscreteRequest) (q : Fin k → RealRequest),
      RequestsConverge P b z r q →
      ∃ ι : ℕ → ℕ, StrictMono ι ∧
      ∃ μ : Measure ((ℕ → Fin k → PeelingSequence) × (Fin k → S07.CornerPath)),
        IsProbabilityMeasure μ ∧
        (∀ n, μ.map (fun x => x.1 n) = finiteRouteLaw (b (ι n)) (r (ι n))) ∧
        μ.map Prod.snd = sameFieldFamilyLaw z q ∧
        ∀ᵐ x ∂μ, FamilyMarked (P ∘ ι) (b ∘ ι) (r ∘ ι) x.1 x.2

example {k : ℕ} (b : SideLengths) (r : Fin k → DiscreteRequest) :
    targetTreeLaw 0 b r = Measure.dirac (fun _ _ => none) := rfl
example {k : ℕ} (v : S07.CornerPath) : realForkKey v none = none := rfl
example (b : SideLengths) : requestStart b none = b := rfl

end CriticalFK.S08
