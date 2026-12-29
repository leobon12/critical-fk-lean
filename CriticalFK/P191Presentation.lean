import CriticalFK.S09DefsMarked
import CriticalFK.S09StatementsTours

/-! What a coupled sequence of marked finite spheres and a marked continuum sphere has to carry,
so that the theorems of Section 5.5 apply: one filled-contour presentation, the routing of all
loops, the areas of disjoint cells, the three marks, and the two sides of the central loop. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P191
open S09

/-- The marked loop is a simple loop of the plane of zero area. -/
def RegularLoop (y : SphereMarked) : Prop :=
  y.2.1.IsSimple ∧ (OnePoint.infty : ST3.Sphere) ∉ y.2.1.trace ∧
    (y.1.1.1.2 : Measure ST3.Sphere) y.2.1.trace = 0

/-- Matched areas. The open parts `C a` of the limit cells are disjoint and dense in the cells;
the parts `A n a` of the finite cells are disjoint. At each accuracy finitely many small cells
carry almost all area, and their areas converge. -/
def CellAreas {x : ℕ → FiniteSample} (p : ComparisonPresentation x) (ν : Measure ST3.Sphere) : Prop :=
  ∃ (C : List ℕ → Set ST3.Sphere) (A : ∀ n, List ℕ → Set (Source (x n))),
    (∀ a, C a ⊆ p.data.limitCell a ∧ p.data.limitCell a ⊆ closure (C a)) ∧
    (∀ n a, MeasurableSet (A n a) ∧ A n a ⊆ p.data.cells n a) ∧
    ∀ ε > 0, ∀ η > 0, ∃ J : Finset (List ℕ),
      (∀ a ∈ J, MeasurableSet (C a) ∧ Metric.diam (C a) < ε) ∧
      Set.PairwiseDisjoint (J : Set (List ℕ)) C ∧
      ν (⋃ a ∈ J, C a)ᶜ < ENNReal.ofReal η ∧
      (∀ n, Set.PairwiseDisjoint (J : Set (List ℕ)) (A n)) ∧
      ∀ a ∈ J, Tendsto (fun n => (ST1.area (ST1.representative (x n).2.1).1.val (A n a)).toReal)
        atTop (𝓝 ((ν (C a)).toReal))

/-- The sampled area marks are read by the common sphere at the limiting marks. -/
def MarksMatch {x : ℕ → FiniteSample} (p : ComparisonPresentation x) (q : Fin 3 → ST3.Sphere) : Prop :=
  ∀ i : Fin 3, ∀ ε > 0, ∀ᶠ n in atTop, ∀ u,
    p.source n u = (x n).2.2.val i → dist (p.quotient u) (q i) < ε

/-- All data of one coupled marked sample. -/
def MarkedPresentation (x : ℕ → FiniteMarked) (y : SphereMarked) : Prop :=
  ∃ p : ComparisonPresentation (fun n => (x n).1), PresentationInput p ∧
    CellAreas p (y.1.1.1.2 : Measure ST3.Sphere) ∧ MarksMatch p y.1.2 ∧
    (∃ r : TourRouting (fun n => (x n).1) y.1,
      (∀ G : ∀ n, C(Source (x n).1, ST3.Sphere), (∀ n a, G n a = comparisonMaps p n a) →
        TourRoutingInput G r) ∧
      ∃ i : ST3.Occurrence y.1.1.2, ST3.occurrenceLoop i = y.2.1 ∧
        ∀ᶠ n in atTop, r.matchLoop n i = some (x n).2.1) ∧
    ∀ flip : Bool, Tendsto (fun n => markedFillingArea (x n)
      (if flip then !(x n).2.2 else (x n).2.2)) atTop
      (𝓝 (((y.1.1.1.2 : Measure ST3.Sphere)
        (S08.sideDomain y.2.1 (if flip then !y.2.2 else y.2.2))).toReal))

/-- **The step which the skeleton lacks.** Coupled samples of the window laws, on a standard Borel
space, which almost surely carry a marked presentation. This is the realization of the recursive
exploration of the two disks of the central cut (pages 79 to 85) for the actual maps and the actual
critical sphere, at the exact edge number. -/
def WindowRealization (a b : ℝ) : Prop :=
  ∀ r : ℕ → ℕ, StrictMono r → ∃ s : ℕ → ℕ, StrictMono s ∧
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (Q : Measure Ω)
      (X : Ω → ℕ → FiniteMarked) (Y : Ω → SphereMarked),
      IsProbabilityMeasure Q ∧ Measurable X ∧ Measurable Y ∧
      (∀ j, Q.map (fun ω => X ω j) = normalizedFinite (finiteWindowLaw a b (r (s j)))) ∧
      Q.map Y = normalizedFinite (sphereWindowLaw a b) ∧
      ∀ᵐ ω ∂Q, MarkedPresentation (X ω) (Y ω)

end CriticalFK.P191
