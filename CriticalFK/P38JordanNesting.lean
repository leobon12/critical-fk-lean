import CriticalFK.P38JordanEvents
import CriticalFK.P38Nonempty

/-! The deterministic-domain P25 Jordan theorem, used as a named input,
transfers to every active random domain. No P25 statement proof is invoked. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical

namespace CriticalFK.P38
open S10 ST3

/-- The statement of `P25.jordan`. -/
def P25JordanInput : Prop :=
  ∀ (U : Window), P25.BoundedDisk U → ∀ (c : ℝ) (F : Fld U → Layer),
    TwoValuedMap U c (2 * heightGap) (2 * heightGap) F →
      ∀ᵐ h ∂gffLaw U (fun _ => c), ∀ n, CellIndex U (F h) n →
        JordanDisk (onSphere (cell U (F h) n))

theorem ae_jordanChildren (hF : TwoValuedFamilySpec twoValuedFamily)
    (hJordan : P25JordanInput) (U : Window) (hU : P25.BoundedDisk U) (c : ℝ) :
    ∀ᵐ h ∂gffLaw U (fun _ => c), JordanChildren U c h := by
  filter_upwards [hJordan U hU c (rootLayer U c) (rootLayer_map hF hU c)]
    with h hh i hi
  exact jordanTrace_windowBoundary (hh i hi)

theorem ae_node_jordanTrace (hF : TwoValuedFamilySpec twoValuedFamily)
    (hJordan : P25JordanInput) {U : Window} (hU : P25.BoundedDisk U) (c : ℝ) :
    ∀ᵐ h ∂gffLaw U (fun _ => c), ∀ s : ActiveIndex U c h,
      JordanTrace (windowBoundary (nodeState U c h s).1) := by
  filter_upwards [ae_all_node_properties_null hF (null_jordanChildren hF)
    (ae_jordanChildren hF hJordan) hU c] with h hh s
  obtain ⟨s, hn, hs⟩ := s
  cases s with
  | nil => exact (hn rfl).elim
  | cons i s => exact hh s hs.1 i hs.2

theorem ae_nesting_loop_specs (hF : TwoValuedFamilySpec twoValuedFamily)
    (hJordan : P25JordanInput) {U : Window} (hU : P25.BoundedDisk U) (c : ℝ) :
    ∀ᵐ h ∂gffLaw U (fun _ => c), ∀ s : ActiveIndex U c h,
      (nestingLoopReader U c h s).IsSimple ∧
      (nestingLoopReader U c h s).trace =
        frontier (onSphere (nodeState U c h s).1) := by
  filter_upwards [ae_node_jordanTrace hF hJordan hU c] with h hh s
  exact (hh s).reader_spec

theorem nestingCollectionReader_spec_of_boundaries (U : Window) (c : ℝ) (h : Fld U)
    (hj : ∀ s : ActiveIndex U c h,
      JordanTrace (windowBoundary (nodeState U c h s).1))
    (hf : ∀ ε > 0, {s : ActiveIndex U c h |
      ε < Metric.diam (frontier (onSphere (nodeState U c h s).1))}.Finite)
    (hd : Pairwise (fun s t : ActiveIndex U c h =>
      Disjoint (frontier (onSphere (nodeState U c h s).1))
        (frontier (onSphere (nodeState U c h t).1)))) :
    IsNestedReadout U c h (nestingCollectionReader U c h) ∧
      (nestingCollectionReader U c h).IsSimpleDisjoint := by
  let A (s : List ℕ) := s ≠ [] ∧ ActiveNode U c h s
  let l := nestingLoopReader U c h
  have hs (s : ActiveIndex U c h) : (l s).IsSimple := (hj s).reader_spec.1
  have ht (s : ActiveIndex U c h) :
      (l s).trace = frontier (onSphere (nodeState U c h s).1) := (hj s).reader_spec.2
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

theorem ae_nested_readout_of_geometry (hF : TwoValuedFamilySpec twoValuedFamily)
    (hJordan : P25JordanInput) {U : Window} (hU : P25.BoundedDisk U) (c : ℝ)
    (hgeom : ∀ᵐ h ∂gffLaw U (fun _ => c),
      (∀ ε > 0, {s : ActiveIndex U c h |
        ε < Metric.diam (frontier (onSphere (nodeState U c h s).1))}.Finite) ∧
      Pairwise (fun s t : ActiveIndex U c h =>
        Disjoint (frontier (onSphere (nodeState U c h s).1))
          (frontier (onSphere (nodeState U c h t).1)))) :
    ∀ᵐ h ∂gffLaw U (fun _ => c),
      IsNestedReadout U c h (nestingCollectionReader U c h) ∧
      (nestingCollectionReader U c h).IsSimpleDisjoint ∧
      Infinite (Occurrence (nestingCollectionReader U c h)) := by
  filter_upwards [ae_node_jordanTrace hF hJordan hU c, hgeom,
    ae_nested_readout_infinite hF hU c] with h hj hg hn
  obtain ⟨hr, hd⟩ := nestingCollectionReader_spec_of_boundaries U c h hj hg.1 hg.2
  exact ⟨hr, hd, hn _ hr⟩

#print axioms ae_node_jordanTrace
#print axioms ae_nesting_loop_specs
#print axioms ae_nested_readout_of_geometry

end CriticalFK.P38
