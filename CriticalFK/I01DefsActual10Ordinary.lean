import CriticalFK.I01DefsActual10Records

/-! The ordinary experiment of Lemma 10.15, pp.189--191: a critical disk of
perimeter of order `P`, explored from its root slot towards an independent uniform
target, and the offspring disk of the designated aperture, explored from an own
uniform source towards an own uniform target. All coins are fair and fresh. -/
noncomputable section
open MeasureTheory Set
open scoped Classical BigOperators ENNReal
namespace CriticalFK.I01

/-- One step of the exploration which keeps the component of the target slot `x`.
The next polygon is read from its active slot, as in `Represents`. -/
def TargetSplit (T : S08.Filling) (coin : Bool) (x : ℕ) (g : F14.Step)
    (child next : S08.Filling) : Prop :=
  match g with
  | .bridge .left _ => ∃ h : T.1 = child.1+next.1+2,
      BridgeAssembly child.2 next.2 (h ▸ T.2) ∧ g = .bridge .left child.1 ∧ child.1+2 ≤ x ∧ x < T.1
  | .bridge .right _ => ∃ (D : S03.Disk next.1) (h : T.1 = next.1+child.1+2),
      BridgeAssembly D child.2 (h ▸ T.2) ∧ IsReroot D next.2 (next.1-1) ∧
      g = .bridge .right child.1 ∧ 1 ≤ x ∧ x ≤ next.1
  | .face side runs => side = (if coin then .right else .left) ∧ 1 ≤ x ∧ x < T.1 ∧
      ∃ E : S03.Disk next.1, FaceAssembly side runs child.2 E T.2 ∧
        IsReroot E next.2 (ringRoot side runs.length next.1)

/-- Stop before the target would be reached. One coin is used for each ring. -/
def targetedSteps : ℕ → S08.Filling → ℕ → List Bool →
    List (F14.Step × S08.Filling) × S08.Filling
  | 0, T, _, _ => ([],T)
  | fuel+1, T, x, coins =>
    if h : ∃ w : F14.Step × S08.Filling × S08.Filling,
        TargetSplit T (coins.headD false) x w.1 w.2.1 w.2.2 then
      match slotDestination T.1 x [h.choose.1] with
      | some (1,y) =>
          let q := targetedSteps fuel h.choose.2.2 y
            (match h.choose.1 with | .face _ _ => coins.tail | .bridge _ _ => coins)
          ((h.choose.1,h.choose.2.1) :: q.1,q.2)
      | _ => ([],T)
    else ([],T)

def targetedTrace (T : S08.Filling) (x : ℕ) (coins : List Bool) : SegmentTrace :=
  let q := targetedSteps (Nat.card (S03.DiskDart T.2) + 1) T x coins
  ⟨T.1,q.1,q.2⟩

/-- The numerical design, chosen after the test type and before the sizes. -/
structure TargetedDesign where
  lower : ℚ
  upper : ℚ
  time : ℚ

def TargetedDesign.Valid (δ : TargetedDesign) : Prop :=
  0 < δ.lower ∧ δ.lower < δ.upper ∧ 0 < δ.time

structure TargetedSample where
  main : S08.Filling
  coins : List Bool
  target : ℕ
  base : ℕ
  source : ℕ
  innerTarget : ℕ
  innerCoins : List Bool
  tail : List S08.RawMove
  deriving Countable

instance : MeasurableSpace TargetedSample := ⊤
instance : DiscreteMeasurableSpace TargetedSample := ⟨fun _ => trivial⟩

def TargetedSample.trace (y : TargetedSample) : SegmentTrace :=
  targetedTrace y.main y.target y.coins

def TargetedSample.aperture (y : TargetedSample) (e : PassageCase) (r : ℝ) : Aperture :=
  if e.kind = .none then ⟨.none,0⟩ else
    y.trace.aperture (y.trace.label y.base e.half.coordinate) (!e.half.forward)
      (if e.half.forward then y.base + outerCut e r true else y.base - outerCut e r false)

def TargetedSample.offspring (y : TargetedSample) (e : PassageCase) (r : ℝ) : S08.Filling :=
  y.trace.fillingAt (y.aperture e r).step

/-- The inner exploration starts in the whole offspring disk; no earlier run. -/
def targetedView (e : PassageCase) (r : ℝ) (y : TargetedSample) : PassageView where
  trace := y.trace
  base := y.base
  aperture := y.aperture e r
  charge := do
    let J := y.offspring e r
    let x ← y.trace.apertureSlot (y.aperture e r).step (y.trace.label y.base e.half.coordinate)
    let E ← reroot J.2 y.source
    if J.1 ≤ y.source then none else
      some ⟨y.aperture e r, x, initialPolygons J,
        ⟨[],J,y.source,targetedTrace ⟨J.1,E⟩ y.innerTarget y.innerCoins⟩, y.tail, x⟩

/-- Uniform on `0, ..., n-1`; the point mass at zero for `n = 0`. -/
def uniformBelow (n : ℕ) : Measure ℕ :=
  if n = 0 then Measure.dirac 0 else S20.uniformOn (Finset.range n)

/-- Perimeter mixed first, then the disk, its directions and its target. -/
def targetedMain (δ : TargetedDesign) (r P : ℝ) : Measure TargetedSample :=
  (S20.uniformOn (Finset.Icc ⌈(δ.lower : ℝ)*P⌉₊ ⌊(δ.upper : ℝ)*P⌋₊)).bind fun p =>
    (S03.criticalDisk p).bind fun D =>
      ((Measure.pi fun _ : Fin (S03.diskLoops D) => coinLaw).prod (uniformBelow (p-1))).map
        fun w => ⟨⟨p,D⟩, List.ofFn w.1, w.2+1, ⌊(δ.time : ℝ)*r⌋₊, 0, 0, [], []⟩

/-- Source, target, directions and continuation in the designated offspring disk. -/
def targetedInner (e : PassageCase) (r : ℝ) (y : TargetedSample) : Measure TargetedSample :=
  let J := y.offspring e r
  (((uniformBelow J.1).prod (uniformBelow (J.1-1))).prod
    ((Measure.pi fun _ : Fin (S03.diskLoops J.2) => coinLaw).prod
      (S08.rawWordLaw S03.cStar S03.f S03.gTilde (F14.segmentBudget J.1)))).map fun w =>
        { y with source := w.1.1, innerTarget := w.1.2+1, innerCoins := List.ofFn w.2.1,
                 tail := List.ofFn w.2.2 }

def targetedLaw (e : PassageCase) (δ : TargetedDesign) (r P : ℝ) : Measure TargetedSample :=
  (targetedMain δ r P).bind (targetedInner e r)

/-- The strict (inset) buffers. An ordinary sample has no bad-time grid. -/
def targetedBuffered (e : PassageCase) (r P : ℝ) : Set TargetedSample :=
  {y | S20.Buffered e.regime r P (buffersOf e r P 0 (targetedView e r y))
    e.hasHelper (decide (e.kind ≠ .none)) true}

/-- Retained records of the buffered ordinary samples, without normalization. -/
def targetedRecords (e : PassageCase) (δ : TargetedDesign) (r P : ℝ) : Measure PassageRecord :=
  ((targetedLaw e δ r P).restrict (targetedBuffered e r P)).map
    fun y => passageRecord e r P (targetedView e r y)

/-- The perimeter unit of (11.1) which belongs to the time unit `r`. -/
def unitPerimeter (r : ℝ) : ℝ := (2 / Real.pi ^ 2) * r * Real.log r

theorem targetedSteps_zero (T : S08.Filling) (x : ℕ) (coins : List Bool) :
    targetedSteps 0 T x coins = ([],T) := rfl

end CriticalFK.I01
