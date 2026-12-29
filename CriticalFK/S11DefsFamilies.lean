import CriticalFK.S11DefsTargetReadout

noncomputable section
open Set MeasureTheory IGBlueprint
open scoped Classical
namespace CriticalFK.S11

structure TargetFamilyPattern where
  crossing : List (CellPattern × TargetSystem Sph)
  internal : Window → ℝ → Bool → Fin 3 → TargetSystem Sph
  internalPresent : Window → ℝ → Bool → Fin 3 → Bool

def internalReader (R : TargetFamilyPattern) (C : UnroutedCaller) : TargetSystem Sph :=
  R.internal C.node.domain C.node.mean C.interiorSide C.kind

def crossingRelevant (d : DepthReader) (w : ComparisonSample) (s n : ℕ)
    (K : Set ℂ) (U : Window) : Prop :=
  Present d w.1 s n ∧ CrossingCaller (slotCaller d w.1 s n) K (points U)

def internalRelevant (d : DepthReader) (w : ComparisonSample) (s n : ℕ)
    (K : Set ℂ) (U : Window) : Prop :=
  Present d w.1 s n ∧ InternalCaller (slotCaller d w.1 s n) (points U) ∧
    (points (slotCaller d w.1 s n).node.domain ∩ K).Nonempty

def RealizesTargetFamily (d : DepthReader) (w : ComparisonSample)
    (K : Set ℂ) (V U : Window) (anchors : List DirectedPortion)
    (origins : ℕ → DepthOrigins) (R : TargetFamilyPattern) (s : ℕ) : Prop :=
  (∀ n, crossingRelevant d w s n K U →
    ∃ T, (restrictCaller (slotCaller d w.1 s n) V (origins s), T) ∈ R.crossing ∧
      SameTargetSystem (localBoundaryMeasure w s n V) (targetPoint w s n)
        (targetReadout d w s n (pt '' K) V U anchors) T) ∧
  (∀ e ∈ R.crossing, ∃ n, crossingRelevant d w s n K U ∧
    restrictCaller (slotCaller d w.1 s n) V (origins s) = e.1 ∧
    SameTargetSystem (localBoundaryMeasure w s n V) (targetPoint w s n)
      (targetReadout d w s n (pt '' K) V U anchors) e.2) ∧
  (∀ n, internalRelevant d w s n K U →
    let C := slotCaller d w.1 s n
    R.internalPresent C.node.domain C.node.mean C.interiorSide C.kind = true ∧
    SameTargetSystem (localBoundaryMeasure w s n V) (targetPoint w s n)
      (targetReadout d w s n (pt '' K) V U anchors) (internalReader R C)) ∧
  ∀ A c side kind, R.internalPresent A c side kind = true →
    ∃ n, internalRelevant d w s n K U ∧
      (slotCaller d w.1 s n).node.domain = A ∧ (slotCaller d w.1 s n).node.mean = c ∧
      (slotCaller d w.1 s n).interiorSide = side ∧ (slotCaller d w.1 s n).kind = kind

/-- Coverage prevents a vacuous empty-anchor reader from discarding every
crossing branch. Both dense tests and length-almost every target are covered. -/
def AnchorsComplete (d : DepthReader) (w : ComparisonSample)
    (K : Set ℂ) (V U : Window) (anchors : List DirectedPortion) : Prop :=
  ∀ s n, Present d w.1 s n →
    let good := fun y : Sph =>
      (∀ a b, IsPassage (onSphere V) (onSphere U) (fanPortion d w s n y) a b →
        ∃ A ∈ anchors, Traverses (fanPortion d w s n y) A a b) ∧
      (fanPortion d w s n y).trace ∩ (pt '' K) ⊆
        ⋃ r ∈ anchoredReadout (pt '' K) V (callerRegion w s n) (callerChart w s n y)
          anchors (fanPortion d w s n y), r.portion.trace
    (∀ j, good (targetPoint w s n j)) ∧
      ∀ᵐ y ∂(((w.1.quantum s n).disk.2.2 : Measure ℂ).map
        (w.1.quantum s n).embed), good y ∧
        (y ∉ onSphere V →
          anchoredReadout (pt '' K) V (callerRegion w s n) (callerChart w s n y)
            anchors (fanPortion d w s n y) ∈
              (targetReadout d w s n (pt '' K) V U anchors).exteriorPortions)

/-- "Whole internal subtrees have common determined geometry" (P6.11, p. 101): a
caller near K inside W is a caller of every other copy, if the base wall of its hierarchy
has its disk in the common field. A small child of a crossing caller can be inside U and
exist in some copies only; those are among the finitely many alternatives. -/
def CommonInternalSubtrees (d : DepthReader) (w : ComparisonSample)
    (K : Set ℂ) (W U : Window) : Prop :=
  ∀ s t n, internalRelevant d w s n K W →
    closure (onSphere (slotCaller d w.1 s n).root.domain) ⊆ onSphere U →
    ∃ m, internalRelevant d w t m K W ∧
      SameCaller (slotCaller d w.1 s n) (slotCaller d w.1 t m)

/-- Finitely many alternatives for the whole family near K, with a margin window W
which separates crossing from internal callers. All alternatives read an internal caller
with the same key in the same way; the SET of the internal callers is common for whole
internal subtrees only. Repair: before, all alternatives
had the same set of internal callers, also of the small children of crossing callers,
which is false, and W was U itself, where the list need not be finite. -/
def FiniteTargetFamilies (d : DepthReader) (w : ComparisonSample)
    (K : Set ℂ) (V U : Window) : Prop :=
  ∃ W : Window, Margin V W U ∧
  ∃ anchors : List DirectedPortion, ∃ origins : ℕ → DepthOrigins,
    ValidDepthOrigins K U origins ∧ AnchorsComplete d w K V U anchors ∧
    (∃ alternatives : List TargetFamilyPattern,
      (∀ s, ∃ R ∈ alternatives, RealizesTargetFamily d w K V W anchors origins R s) ∧
      ∀ R ∈ alternatives, ∀ S ∈ alternatives, R.internal = S.internal) ∧
    CommonInternalSubtrees d w K W U

/-- Exact portions and chronology are recomputed from the same field for
any dense ordinary target refinement; the output does not use target ranks. -/
def TargetRefinement (w : ComparisonSample) (e : EndpointArray) : Prop :=
  ∀ s n, (e s n).1 = (w.2 s n).1 ∧
    range (w.2 s n).2 ⊆ range (e s n).2 ∧
    (∀ y ∈ range (e s n).2, y ∈ S04.boundaryCircle ∧ y ≠ (e s n).1)

example (R : TargetFamilyPattern) (C : UnroutedCaller) :
    internalReader R C = R.internal C.node.domain C.node.mean C.interiorSide C.kind := rfl

end CriticalFK.S11
