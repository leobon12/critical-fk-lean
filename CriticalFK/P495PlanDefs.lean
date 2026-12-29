import CriticalFK.P495FiniteLift
import CriticalFK.P495RoundFamily
import CriticalFK.P495RoundGeometry
import CriticalFK.P495TripleObservation
import CriticalFK.P495CountableChoice
import CriticalFK.P495AllLengths
import CriticalFK.P495Remark
import CriticalFK.P495SideAssembly
import CriticalFK.P192Push

/-! Interfaces separating the remaining measurable marking argument for P495. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace CriticalFK.P495
open S48 S09 S08 ST3

abbrev PlanMarks (x : FiniteMarked) :=
  ST1.MarkTriple (ST1.representative x.1.2.1).1.val

abbrev PlanTriple := Fin 3 → Sphere

def finiteResampling (x : FiniteMarked) : Measure FiniteMarked :=
  (ST1.markMeasure (ST1.representative x.1.2.1).1.val).map (remark x)

def sphereResampling (r : CutRecord) (side : Bool) : Measure SphereMarked :=
  (ST2.threeAreaMarks (r.1.1.2 : Measure Sphere)).map (fun p => recordSphere r p side)

structure PlanRecordLaw (J : Measure CutRecord) : Prop where
  palm : J.map Prod.fst = criticalDecoratedPalm
  pair : J.map recordPair = decoratedPairLaw (quantumPairLaw 2 criticalPalmConstant)
    (nestedDiskLaw 1 zero_lt_one : Measure LoopCollection)
  good : ∀ᵐ r ∂J, RecordGood r

def FiniteResamplingFacts : Prop :=
  Measurable finiteResampling ∧
  ∀ (a b : ℝ) (side : Bool) (m : ℕ),
    (normalizedFinite (finiteSideWindow a b side m)).bind finiteResampling =
      normalizedFinite (finiteSideWindow a b side m)

def SphereResamplingFacts : Prop :=
  (∀ side, Measurable (fun r => sphereResampling r side)) ∧
  ∀ (J : Measure CutRecord), PlanRecordLaw J → ∀ (a b : ℝ), 0 < a → a < b →
    ∀ side, (normalizedFinite (recordWindow J a b)).bind
      (fun r => sphereResampling r side) = normalizedFinite (sphereWindowLaw a b)

def PlanLengths (L : ST2.State × Loop → ℝ) (r : CutRecord) : Prop :=
  ∀ i : Occurrence r.1.2.1,
    L (r.1.1, occurrenceLoop i) = intrinsicLength r.1.1 (occurrenceLoop i)

/-- The selected placements vary over a countable set at each finite core.
Only their success event has to be invariant under changing the source marks. -/
structure RoundSelector (L : ST2.State × Loop → ℝ) (ε : ℝ) where
  pick : (x : FiniteMarked) → CutRecord →
    Option (RoundPlacement x false × RoundPlacement x true)
  countable : ∀ x, (range (pick x)).Countable
  fibers : ∀ x p, MeasurableSet {r | pick x r = p}
  success : ∀ x r p, pick x r = some p → roundFullTest p L ε r
  covers : ∀ x r, RecordGood r → PlanLengths L r →
    (∃ G₀ G₁ η₀ η₁, Seamed (ε / 8) x r G₀ G₁ η₀ η₁) →
      (pick x r).isSome = true
  event_measurable : MeasurableSet
    {q : FiniteMarked × CutRecord | (pick q.1 q.2).isSome = true}
  marks_event : ∀ x (p : PlanMarks x) r,
    (pick (remark x p) r).isSome = (pick x r).isSome

def SelectorFacts : Prop :=
  ∀ (L : ST2.State × Loop → ℝ), Measurable L → ∀ ε : ℝ, 0 < ε →
    Nonempty (RoundSelector L ε)

def selectorBad {L ε} (T : RoundSelector L ε) (x : FiniteMarked) :
    Set (CutRecord × (PlanMarks x × PlanTriple)) :=
  {q | match T.pick x q.1 with
    | none => False
    | some p => ∃ i : Fin 3,
        3 * ε ≤ dist (roundColored p.1 p.2 q.1.2.2.1 (q.2.1.val i))
          (coloredTarget (readableClosedSide q.1) (q.2.2 i))}

def CoreKernelFacts : Prop :=
  ∀ (L : ST2.State × Loop → ℝ) (ε : ℝ), 0 < ε →
    ∀ (T : RoundSelector L ε) (x : FiniteMarked),
    MeasurableSet (selectorBad T x) ∧
    ∀ (ρ : Measure CutRecord), SFinite ρ →
      ∃ Γ : Kernel CutRecord (PlanMarks x × PlanTriple), IsMarkovKernel Γ ∧
        ∀ᵐ r ∂ρ,
          (Γ r).map Prod.fst = ST1.markMeasure (ST1.representative x.1.2.1).1.val ∧
          (Γ r).map Prod.snd = ST2.threeAreaMarks (r.1.1.2 : Measure Sphere) ∧
          ((T.pick x r).isSome = true →
            Γ r {p | (r, p) ∈ selectorBad T x} ≤ ENNReal.ofReal (12 * ε))

/-- Numerical comparisons expressed entirely through Borel record coordinates. -/
def planNumeric (ε : ℝ) (x : FiniteMarked) (r : CutRecord) : Prop :=
  (∀ side : Bool,
    |markedFillingArea x side - (if side then 1 - r.2.1.1.2 else r.2.1.1.2)| < ε) ∧
  |(S03.bluePerimeter (ST1.representative x.1.2.1) x.2.1 : ℝ) / S03.B x.1.1 -
    r.2.1.1.1| < ε ∧
  |(S03.redPerimeter (ST1.representative x.1.2.1) x.2.1 : ℝ) / S03.B x.1.1 -
    r.2.1.1.1| < ε

def RecoveryFacts : Prop :=
  (∀ ε, MeasurableSet {q : FiniteMarked × CutRecord | planNumeric ε q.1 q.2}) ∧
  (∀ (r : CutRecord), RecordGood r → ∀ (n : ℕ → ℕ), Tendsto n atTop atTop →
    ∀ (x : ℕ → FiniteMarked) (c : ℕ → P191.CutCode),
    (∀ j, FiniteCut (x j) (c j)) → (∀ j, ((x j).1.1 : ℕ) = n j) →
    (∀ ε > 0, ∀ᶠ j in atTop, PairNear ε (n j) (c j) (recordPair r)) →
    ∀ ε > 0, ∀ᶠ j in atTop, planNumeric ε (x j) r) ∧
  ∀ (L : ST2.State × Loop → ℝ) (ε : ℝ), 0 < ε → 3 * ε ≤ 1 →
    ∀ (x : FiniteMarked) (r : CutRecord), RecordGood r → PlanLengths L r →
    ∀ (p : RoundPlacement x false × RoundPlacement x true), roundFullTest p L ε r →
    ∀ (m : PlanMarks x) (y : PlanTriple),
    (∀ i, dist (roundColored p.1 p.2 r.2.2.1 (m.val i))
      (coloredTarget (readableClosedSide r) (y i)) < 3 * ε) →
    planNumeric (20 * ε) x r →
      P191.SidesNear (20 * ε) (remark x m) (recordSphere r y x.2.2)

def PushBoundFacts : Prop :=
  ∀ (W V : Type) [MeasurableSpace W] [StandardBorelSpace W]
    [MeasurableSpace V] [MeasurableEq V] (μ : Measure W), IsFiniteMeasure μ →
    ∀ (f : W → V), Measurable f → ∀ (B : Set W), MeasurableSet B →
    ∀ (P : V → Prop), (∀ᵐ w ∂μ, w ∉ B → P (f w)) →
      (μ.map f) {v | ¬ P v} ≤ μ B

abbrev PlanCutSpace := (ℕ → FiniteMarked) × ((ℕ → P191.CutCode) × CutRecord)

structure PlanCutInput (a b : ℝ) (side : Bool) (n : ℕ → ℕ)
    (J : Measure CutRecord) (R : Measure PlanCutSpace) : Prop where
  prob : IsProbabilityMeasure R
  left : ∀ j, R.map (fun x => x.1 j) = normalizedFinite (finiteSideWindow a b side (n j))
  right : R.map (fun x => x.2.2) = normalizedFinite (recordWindow J a b)
  good : ∀ᵐ x ∂ R, RecordGood x.2.2 ∧
    (∀ j, FiniteCut (x.1 j) (x.2.1 j) ∧ (x.1 j).2.2 = side ∧
      ((x.1 j).1.1 : ℕ) = n j + 1) ∧
    ∀ ε > 0, ∀ᶠ j in atTop, PairNear ε (n j + 1) (x.2.1 j) (recordPair x.2.2)

def PlanSideCouplings (a b : ℝ) (side : Bool) (n : ℕ → ℕ) : Prop :=
  ∀ ε > 0, ∀ᶠ j in atTop,
    P191.CoupledUpTo ε (normalizedFinite (finiteSideWindow a b side (n j)))
      (normalizedFinite (sphereWindowLaw a b)) (P191.SidesNear ε)

end CriticalFK.P495
