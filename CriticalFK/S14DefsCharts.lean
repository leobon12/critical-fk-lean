import CriticalFK.S14DefsKernels
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! Matching data, pp. 129–134. The arguments below are the *owner's* types:
S12 instructions, local ordered geometry, occurrence interface maps, S/I/G,
lattice/residue types and closed viable cases. No duplicate mosaic, projection,
source-pool or interface object is defined here. Products carry product sigma
algebras; lists carry their usual disjoint-union sigma algebra. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace CriticalFK.S14

/-- Exact retained data. The last list contains actual real translation values,
not merely matrix ranks or a count of possible shifts. Cases include singletons. -/
abbrev MatchingSignature (Instruction Geometry Interface S I G Lattice Case : Type*) :=
  Instruction × Geometry × Interface × S × I × G × Lattice × Case × List ℝ

/-- A selected mosaic and its ordered finite retained chart data. -/
abbrev MatchingChart (Mosaic Signature : Type*) := Mosaic × List Signature

/-- One finite catalogue for ALL exterior copies and ALL extraction labels.
Selection is separate from this data structure; no existence theorem is assumed. -/
abbrev MatchingCatalogue (L Library Signature : Type*) := L × Library → List Signature

/-- Neutrality is an equality of joint laws, not independence after averaging X. -/
def ChartNeutral {X Mark V : Type*} [MeasurableSpace X] [MeasurableSpace Mark]
    [MeasurableSpace V] (P : Measure (X × Mark × V)) (κ : Kernel X V)
    (q : Kernel X Mark) : Prop :=
  P = ((P.map Prod.fst) ⊗ₘ (q ×ₖ κ)).map (fun p => (p.1, p.2.1, p.2.2))

/-- Domination includes every conditioned parameter, including residue/type and
counted jump marks. Its domain is deliberately the FULL marked chart code. -/
def SupportedChartLaw {Chart : Type*} [MeasurableSpace Chart]
    (chosen neutral : Measure Chart) : Prop := chosen ≪ neutral

/-- All retained signatures must occur exactly, including their numerical offsets. -/
def CatalogueCovers {Signature : Type*} (catalogue : List Signature)
    (retained : ℕ → List Signature) : Prop :=
  ∀ n s, s ∈ retained n → s ∈ catalogue

/-- The same finite list is reused under every readout; no label-dependent refinement. -/
def CatalogueReads {A X Signature Y : Type*} (catalogue : List Signature)
    (read : A → Signature → Y) (selected : X → Signature) (output : A → X → Y) : Prop :=
  (∀ x, selected x ∈ catalogue) ∧ ∀ a x, output a x = read a (selected x)

/-- Fixed interface origins are part of the record before finite fibres are used. -/
def exactOffsets {Point : Type*} (source target : ℝ → Point)
    (sourceOrigin targetOrigin : ℝ) (sourceLabels targetLabels : Set ℝ)
    (bindings : Set Point) : Set ℝ :=
  {d | ∃ p ∈ bindings, ∃ s t : ℝ,
    s ∈ sourceLabels ∧ t ∈ targetLabels ∧ source s = p ∧ target t = p ∧
    d = (t - targetOrigin) - (s - sourceOrigin)}

/-- Zero and singleton viable intervals are retained by the use of Icc. -/
def viableOffsets {Point : Type*} (source target : ℝ → Point)
    (sourceOrigin targetOrigin lo hi : ℝ) (sourceLabels targetLabels : Set ℝ)
    (bindings : Set Point) : Set ℝ :=
  exactOffsets source target sourceOrigin targetOrigin sourceLabels targetLabels bindings ∩ Icc lo hi

theorem singleton_catalogue_covers {S : Type*} (s : S) :
    CatalogueCovers [s] (fun _ => [s]) := by
  intro _ _ h
  exact h

theorem identity_zero_offset :
    0 ∈ exactOffsets (id : ℝ → ℝ) id 0 0 (Icc 0 1) (Icc 0 1) {0} := by
  exact ⟨0, rfl, 0, 0, by simp, by simp, rfl, rfl, by simp⟩

theorem singleton_viable_offset :
    0 ∈ viableOffsets (id : ℝ → ℝ) id 0 0 0 0 (Icc 0 1) (Icc 0 1) {0} := by
  exact ⟨identity_zero_offset, le_rfl, le_rfl⟩

end CriticalFK.S14
