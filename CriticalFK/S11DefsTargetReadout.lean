import CriticalFK.S11DefsExperiment
import CriticalFK.S11DefsMatching

/-! Total local target readers. Finite alternatives concern these whole
target-valued functions, including exact local endpoints and prefix trees. -/
noncomputable section
open Set MeasureTheory IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.S11

def commonPrefix (p q : DirectedPortion) : DirectedPortion :=
  Classical.epsilon fun a : DirectedPortion => a.Prefix p ∧ a.Prefix q ∧
    ∀ b : DirectedPortion, b.Prefix p → b.Prefix q → b.Prefix a

def markerPoint (a : DirectedPortion) : Sph := a.run (1 / 2)

def orderedEnds (anchors : List DirectedPortion) (p : DirectedPortion) :
    List (Endpoint Sph × Sph) :=
  ([(Endpoint.source p.start, p.start)] ++
    ((anchors.filter (fun a => markerPoint a ∈ p.trace)).map
      (fun a => (Endpoint.marker a, markerPoint a))) ++
    [(Endpoint.target p.finish, p.finish)]).mergeSort
      (fun a b => p.firstTime {a.2} ≤ p.firstTime {b.2})

/-- `firstDirection` for a domain R of the sphere, which may contain the pole. -/
def firstDirectionIn (R : Set Sph) (f : SphereMap)
    (c : DirectedPortion) (s t : ℝ) : FirstBoundaryDirection :=
  if ∃ u ∈ Ioc s t, c.run u ∈ frontier R then
    some (decide (0 < (value (InverseOn f (closure half)
      (c.run (sInf (insert t {u | u ∈ Ioc s t ∧ c.run u ∈ frontier R}))))).re))
  else none

lemma firstDirectionIn_onSphere (U : Window) :
    firstDirectionIn (onSphere U) = firstDirection U := rfl

def anchoredReadout (K : Set Sph) (V : Window) (R : Set Sph) (f : SphereMap)
    (anchors : List DirectedPortion) (p : DirectedPortion) : List (DirectedRecord Sph) :=
  let ends := orderedEnds anchors p
  ((ends.zip ends.tail).map (fun ab =>
    { initial := ab.1.1, terminal := ab.2.1,
      portion := p.between ab.1.2 ab.2.2,
      firstDirection := firstDirectionIn R f p (p.firstTime {ab.1.2}) (p.firstTime {ab.2.2})
      : DirectedRecord Sph })).filter
        (fun r => (r.portion.trace ∩ K).Nonempty ∧ r.portion.trace ⊆ onSphere V)

def UsesAnchor (p a : DirectedPortion) : Prop :=
  ∃ s t : ℝ, 0 ≤ s ∧ s < t ∧ t ≤ 1 ∧ p.part s t = a

def branchForTarget (d : DepthReader) (w : ComparisonSample) (s n : ℕ)
    (y : ℂ) : DirectedPortion := fanPortion d w s n ((w.1.quantum s n).embed y)

/-- The targets whose path uses the marker a form one interval, and their paths have one
common beginning up to a. All clauses hold for almost every target: at a contact point or
an interval end `fanPortion` is an unspecified value. -/
def AnchorIntervalSpec (d : DepthReader) (w : ComparisonSample) (s n : ℕ)
    (a : DirectedPortion) (I : TargetInterval ℂ) : Prop :=
  I.left ∈ S04.boundaryCircle ∧ I.right ∈ S04.boundaryCircle ∧
  S04.turn (w.2 s n).1 I.left < S04.turn (w.2 s n).1 I.right ∧
  (∀ᵐ y ∂((w.1.quantum s n).disk.2.2 : Measure ℂ),
    UsesAnchor (branchForTarget d w s n y) a ↔
      y ∈ I.carrier (S04.turn (w.2 s n).1)) ∧
  ((w.1.quantum s n).disk.2.2 : Measure ℂ) {I.left, I.right} = 0 ∧
  ∃ q : DirectedPortion, ∀ᵐ y ∂((w.1.quantum s n).disk.2.2 : Measure ℂ),
    y ∈ I.carrier (S04.turn (w.2 s n).1) →
      (branchForTarget d w s n y).between (sourcePoint w s n) a.finish = q

def anchorInterval (d : DepthReader) (w : ComparisonSample) (s n : ℕ)
    (a : DirectedPortion) : Option (TargetInterval ℂ) :=
  if h : ∃ I, AnchorIntervalSpec d w s n a I then some h.choose else none

def anchorRepresentative (d : DepthReader) (w : ComparisonSample) (s n : ℕ)
    (a : DirectedPortion) : Sph :=
  if h : ∃ j, UsesAnchor (fanPortion d w s n (targetPoint w s n j)) a
  then targetPoint w s n (Nat.find h) else sourcePoint w s n

def targetReadout (d : DepthReader) (w : ComparisonSample) (s n : ℕ)
    (K : Set Sph) (V U : Window) (anchors : List DirectedPortion) : TargetSystem Sph :=
  let paths := fanPortion d w s n
  let read := fun y p => anchoredReadout K V (callerRegion w s n)
    (callerChart w s n y) anchors p
  let localRead := fun y => if y ∈ onSphere V then read y (paths y) else []
  { portions := localRead
    commonPrefix := fun y z => if y ∈ onSphere V ∧ z ∈ onSphere V
      then read y (commonPrefix (paths y) (paths z)) else []
    anchorIntervals := fun j => ((anchors[j]?).bind (anchorInterval d w s n)).map
      (fun I => ⟨(w.1.quantum s n).embed I.left, (w.1.quantum s n).embed I.right⟩)
    chartOrder := fun y => (localRead y).map fun _ => 0
    branchGrouping := fun y i j => decide (∃ a b, anchors[i]? = some a ∧
      anchors[j]? = some b ∧ UsesAnchor (paths y) a ∧ UsesAnchor (paths y) b ∧
      (paths y).precedes (markerPoint a) (markerPoint b))
    exteriorPortions := {r | ∃ j, targetPoint w s n j ∉ onSphere V ∧
      r = read (targetPoint w s n j) (paths (targetPoint w s n j))}
    anchorPrefix := fun i j => match anchors[i]?, anchors[j]? with
      | some a, some b => if (∃ j, UsesAnchor (paths (targetPoint w s n j)) a) ∧
          (∃ j, UsesAnchor (paths (targetPoint w s n j)) b) then
          read (anchorRepresentative d w s n a) (commonPrefix
            ((paths (anchorRepresentative d w s n a)).through {a.finish})
            ((paths (anchorRepresentative d w s n b)).through {b.finish})) else []
      | _, _ => [] }

/-- The finite record preserves EXACT local endpoints. Only nonlocal
endpoints are collapsed to a gap index in the given finite boundary cover. -/
def codeIntervalEnd (q : QuantumChart) (V : Window) (cuts : List ℂ)
    (source y : ℂ) : IntervalEnd Sph :=
  if q.embed y ∈ onSphere V then .local (q.embed y)
  else .exterior ((cuts.filter (fun z => S04.turn source z < S04.turn source y)).length)

def jointIntervalRecord (d : DepthReader) (w : ComparisonSample) (s n : ℕ)
    (K : Set Sph) (V U : Window) (anchors : List DirectedPortion) (cuts : List ℂ) :
    JointIntervalRecord Sph :=
  { endpoints := fun j => ((anchors[j]?).bind (anchorInterval d w s n)).map fun I =>
      (codeIntervalEnd (w.1.quantum s n) V cuts (w.2 s n).1 I.left,
       codeIntervalEnd (w.1.quantum s n) V cuts (w.2 s n).1 I.right)
    anchorOrder := fun y => if y ∈ onSphere V then ((List.range anchors.length).filter fun j =>
      ∃ a, anchors[j]? = some a ∧ UsesAnchor (fanPortion d w s n y) a).mergeSort
        (fun i j => (fanPortion d w s n y).firstTime
          {markerPoint (anchors[i]?.getD (Curve.const y))} ≤
          (fanPortion d w s n y).firstTime {markerPoint (anchors[j]?.getD (Curve.const y))}) else []
    toAnchor := fun j => (targetReadout d w s n K V U anchors).anchorPrefix j j }

/-- Two interval records agree at the tests and at almost every local target. Equality
of the whole functions `anchorOrder` would read the unspecified paths of the exceptional
targets, and these differ from copy to copy. -/
def SameIntervalRecord (w : ComparisonSample) (s n : ℕ) (V : Window)
    (R T : JointIntervalRecord Sph) : Prop :=
  R.endpoints = T.endpoints ∧ R.toAnchor = T.toAnchor ∧
  (∀ j, R.anchorOrder (targetPoint w s n j) = T.anchorOrder (targetPoint w s n j)) ∧
  ∀ᵐ y ∂localBoundaryMeasure w s n V, R.anchorOrder y = T.anchorOrder y

example (q : QuantumChart) (V : Window) (cuts : List ℂ) (x y : ℂ)
    (h : q.embed y ∈ onSphere V) :
    codeIntervalEnd q V cuts x y = .local (q.embed y) := by
  rw [codeIntervalEnd, if_pos h]

end CriticalFK.S11
