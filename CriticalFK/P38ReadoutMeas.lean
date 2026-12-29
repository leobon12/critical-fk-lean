import CriticalFK.P38WindowBoundary
import CriticalFK.P38NodeMeasurable
import CriticalFK.P13Counting

/-! Measurable assembly of a selected countable family of Jordan boundaries.
Local finiteness and Jordan geometry are used for correctness, not for
measurability of the totalized reader. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory TopologicalSpace IGBlueprint
open scoped Classical ENNReal

namespace CriticalFK.P38
open ST3

theorem counting_indexedCollection {ι : Type*} (l : ι → NonconstantLoop)
    (hl : LocallyFiniteLoops l) :
    P13.counting (indexedCollection l hl) =
      Measure.sum (fun i => Measure.dirac (l i).val) :=
  (Measure.sum_comp_equiv (indexedOccurrenceEquiv l hl)
    (fun i => Measure.dirac (occurrenceLoop i))).symm

def selectedLoopMeasure {ι : Type*} (A : ι → Prop) (l : ι → Loop) : Measure Loop :=
  Measure.sum fun i => if A i then Measure.dirac (l i) else 0

def selectedLoopCollection {ι : Type*} (A : ι → Prop) (l : ι → Loop) : LoopCollection :=
  P13.recoverCollection (selectedLoopMeasure A l)

theorem selectedLoopMeasure_eq {ι : Type*} (A : ι → Prop) (l : ι → Loop)
    (hp : ∀ i, A i → 0 < (l i).diameter)
    (hf : LocallyFiniteLoops (fun i : {i // A i} => ⟨l i, hp i i.property⟩)) :
    selectedLoopMeasure A l =
      P13.counting (indexedCollection (fun i : {i // A i} => ⟨l i, hp i i.property⟩) hf) := by
  rw [counting_indexedCollection]
  apply Measure.ext
  intro E hE
  simp only [selectedLoopMeasure, Measure.sum_apply _ hE]
  refine Eq.trans ?_ (tsum_subtype {i | A i} (fun i => (Measure.dirac (l i)) E)).symm
  apply tsum_congr
  intro i
  by_cases hi : A i <;> simp [hi, Set.indicator_apply]

theorem selectedLoopCollection_eq {ι : Type*} (A : ι → Prop) (l : ι → Loop)
    (hp : ∀ i, A i → 0 < (l i).diameter)
    (hf : LocallyFiniteLoops (fun i : {i // A i} => ⟨l i, hp i i.property⟩)) :
    selectedLoopCollection A l =
      indexedCollection (fun i : {i // A i} => ⟨l i, hp i i.property⟩) hf := by
  rw [selectedLoopCollection, selectedLoopMeasure_eq A l hp hf, P13.recoverCollection_counting]

theorem measurable_selectedLoopMeasure {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    {A : Ω → ι → Prop} {l : Ω → ι → Loop}
    (hA : ∀ i, MeasurableSet {ω | A ω i}) (hl : ∀ i, Measurable (fun ω => l ω i)) :
    Measurable (fun ω => selectedLoopMeasure (A ω) (l ω)) := by
  apply Measure.measurable_of_measurable_coe
  intro E hE
  simp only [selectedLoopMeasure, Measure.sum_apply _ hE]
  apply Measurable.tsum
  intro i
  have hm : Measurable (fun ω => if A ω i then (Measure.dirac (l ω i)) E else 0) :=
    ((Measure.measurable_coe hE).comp (Measure.measurable_dirac.comp (hl i))).ite
    (hA i) measurable_const
  convert hm using 1
  funext ω
  by_cases ha : A ω i <;> simp [ha]

theorem measurable_selectedLoopCollection {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    {A : Ω → ι → Prop} {l : Ω → ι → Loop}
    (hA : ∀ i, MeasurableSet {ω | A ω i}) (hl : ∀ i, Measurable (fun ω => l ω i)) :
    Measurable (fun ω => selectedLoopCollection (A ω) (l ω)) :=
  P13.recoverCollection_measurable.comp (measurable_selectedLoopMeasure hA hl)

def nestingLoopReader (U : Window) (c : ℝ) (h : Fld U) (s : List ℕ) : Loop :=
  compactJordanReader (windowBoundary (nodeState U c h s).1)

def nestingCollectionReader (U : Window) (c : ℝ) (h : Fld U) : LoopCollection :=
  selectedLoopCollection (fun s => s ≠ [] ∧ ActiveNode U c h s) (nestingLoopReader U c h)

theorem measurable_nestingLoopReader (hF : S10.TwoValuedFamilySpec S10.twoValuedFamily)
    {U : Window} (hU : Bornology.IsBounded (points U)) (s : List ℕ) :
    Measurable (fun p : ℝ × Fld U => nestingLoopReader U p.1 p.2 s) :=
  measurable_windowBoundaryLoop (measurable_nodeState hF U s).fst
    (fun p => node_domain_bounded hU p.1 p.2 s)

theorem measurable_nestingCollectionReader
    (hF : S10.TwoValuedFamilySpec S10.twoValuedFamily)
    {U : Window} (hU : Bornology.IsBounded (points U)) :
    Measurable (fun p : ℝ × Fld U => nestingCollectionReader U p.1 p.2) :=
  measurable_selectedLoopCollection
    (fun s => (MeasurableSet.const _).inter (measurableSet_activeNode hF U s))
    (measurable_nestingLoopReader hF hU)

theorem nestingCollectionReader_spec (U : Window) (c : ℝ) (h : Fld U)
    (hj : ∀ s : ActiveIndex U c h, JordanDisk (onSphere (nodeState U c h s).1))
    (hf : ∀ ε > 0, {s : ActiveIndex U c h |
      ε < Metric.diam (frontier (onSphere (nodeState U c h s).1))}.Finite)
    (hd : Pairwise (fun s t : ActiveIndex U c h =>
      Disjoint (frontier (onSphere (nodeState U c h s).1))
        (frontier (onSphere (nodeState U c h t).1)))) :
    IsNestedReadout U c h (nestingCollectionReader U c h) ∧
      (nestingCollectionReader U c h).IsSimpleDisjoint := by
  let A (s : List ℕ) := s ≠ [] ∧ ActiveNode U c h s
  let l := nestingLoopReader U c h
  have he (s : ActiveIndex U c h) : l s = (jordanBoundary _ (hj s)).val :=
    windowBoundaryLoop_eq (hj s)
  have hs (s : ActiveIndex U c h) : (l s).IsSimple := by
    rw [he]
    exact (jordanBoundary_spec _ (hj s)).1
  have ht (s : ActiveIndex U c h) :
      (l s).trace = frontier (onSphere (nodeState U c h s).1) := by
    rw [he]
    exact (jordanBoundary_spec _ (hj s)).2
  have hp (s : List ℕ) (ha : A s) : 0 < (l s).diameter :=
    simple_loop_positive_diameter (hs ⟨s, ha⟩)
  let L (s : {s // A s}) : NonconstantLoop := ⟨l s, hp s s.property⟩
  have hL : LocallyFiniteLoops L := by
    intro ε hε
    have hh (s : {s // A s}) : (L s).val.diameter =
        Metric.diam (frontier (onSphere (nodeState U c h s).1)) := by
      change Metric.diam (l s).trace = _
      rw [ht s]
    simpa only [hh] using hf ε hε
  change IsNestedReadout U c h (selectedLoopCollection A l) ∧
    (selectedLoopCollection A l).IsSimpleDisjoint
  rw [selectedLoopCollection_eq A l hp hL]
  constructor
  · exact ⟨indexedOccurrenceEquiv L hL, fun s => ht s⟩
  · apply indexedCollection_simple_disjoint L hL hs
    intro s t hst
    change Disjoint (l s).trace (l t).trace
    rw [ht, ht]
    exact hd hst

#print axioms measurable_nestingCollectionReader
#print axioms nestingCollectionReader_spec

end CriticalFK.P38
