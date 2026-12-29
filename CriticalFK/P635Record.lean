import CriticalFK.P639Labels
import CriticalFK.P637Charts

/-! P635: the embedded rim and its simple length-marked arcs, directly from
the geometric clauses of a cut record. No field regularity is needed here. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped Classical

namespace CriticalFK.P635
open S08

theorem closure_cont (e : SphereClosureMap) :
    ContinuousOn (closureExtension e) (Metric.closedBall 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply e.continuous.congr
  intro z
  change e z = closureExtension e z
  exact (show closureExtension e z = e z from dite_eq_left z.property).symm

theorem closure_inj {e : SphereClosureMap} (h : Function.Injective e) :
    InjOn (closureExtension e) (Metric.closedBall 0 1) := by
  intro z hz w hw he
  have h1 : closureExtension e z = e ⟨z, hz⟩ := dite_eq_left hz
  have h2 : closureExtension e w = e ⟨w, hw⟩ := dite_eq_left hw
  rw [h1, h2] at he
  exact congrArg Subtype.val (h he)

theorem cut_image {x : PalmPoint} {s : Bool} {d : S04.DiskState} {e : SphereClosureMap}
    (h : InteriorCut 2 x s d e) :
    closureExtension e '' Metric.ball 0 1 = sideDomain x.2.1 s := by
  obtain ⟨M, φ, -, -, -, him, he, -⟩ := h
  rw [← him]
  exact image_congr he

theorem cut_open {x : PalmPoint} {s : Bool} {d : S04.DiskState} {e : SphereClosureMap}
    (h : InteriorCut 2 x s d e) : IsOpen (sideDomain x.2.1 s) := by
  obtain ⟨M, φ, -, hd, hi, him, -⟩ := h
  have h1 : (fun z => M (OnePoint.some (φ z))) '' Metric.ball 0 1 =
      M '' (pt '' (φ '' Metric.ball 0 1)) := by rw [image_image, image_image]; rfl
  rw [← him, h1]
  exact M.isOpenMap _ (OnePoint.isOpenMap_coe _ (P189.image_open hd hi))

theorem cell_rim {η : ST3.Loop} {s : Bool} {E₀ E₁ : ℂ → Sph} {S : Set Sph}
    (h₀ : P639.Cell E₀ (sideDomain η s) S)
    (h₁ : P639.Cell E₁ (sideDomain η (!s)) S)
    (ho₀ : IsOpen (sideDomain η s)) (ho₁ : IsOpen (sideDomain η (!s))) :
    S = η.trace := by
  cases s
  · apply (P639.rim_eq (E := fun b => if b then E₁ else E₀) ?_ ?_).1
    · intro b; cases b
      · exact h₀
      · exact h₁
    · intro b; cases b
      · exact ho₀
      · exact ho₁
  · apply (P639.rim_eq (E := fun b => if b then E₀ else E₁) ?_ ?_).1
    · intro b; cases b
      · exact h₁
      · exact h₀
    · intro b; cases b
      · exact ho₁
      · exact ho₀

/-- The geometric data of a valid pair determine an embedded cell whose
rim is exactly the selected loop. -/
theorem pair_cell0 {x : PalmPoint} {p : QuantumPair} {e : Bool → SphereClosureMap}
    (h : ActualPair 2 x p e) :
    P639.Cell (closureExtension (e false)) (sideDomain x.2.1 x.2.2)
      (closureExtension (e false) '' Metric.sphere 0 1) := by
  exact ⟨closure_cont _, closure_inj h.2.2.2.2.2.2.2.1,
    cut_image h.2.2.2.2.2.1, rfl⟩

theorem pair_cell1 {x : PalmPoint} {p : QuantumPair} {e : Bool → SphereClosureMap}
    (h : ActualPair 2 x p e) :
    P639.Cell (closureExtension (e true)) (sideDomain x.2.1 (!x.2.2))
      (closureExtension (e false) '' Metric.sphere 0 1) := by
  refine ⟨closure_cont _, closure_inj h.2.2.2.2.2.2.2.2.1,
    cut_image h.2.2.2.2.2.2.1, ?_⟩
  exact (P639.seam_rim h.1 h.2.2.2.2.2.2.2.2.2.1
    h.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2).symm

theorem pair_rim {x : PalmPoint} {p : QuantumPair} {e : Bool → SphereClosureMap}
    (h : ActualPair 2 x p e) :
    closureExtension (e false) '' Metric.sphere 0 1 = x.2.1.trace :=
  cell_rim (pair_cell0 h) (pair_cell1 h)
    (cut_open h.2.2.2.2.2.1) (cut_open h.2.2.2.2.2.2.1)

theorem record_cell {r : CutRecord} (h : r.Valid 2) :
    P639.Cell (closureExtension (r.2.2.1 false))
      (sideDomain (S50.Rec.loop r) (S50.Rec.side r)) (S50.Rec.loop r).trace := by
  have hc := pair_cell0 h.1
  have he := pair_rim h.1
  rw [he] at hc
  exact hc

theorem record_arc {r : CutRecord} (h : r.Valid 2) (a : ℝ) {v : ℝ}
    (hv : v ∈ Ioo (0 : ℝ) 1) :
    (S50.Rec.arc r a v).Simple ∧
      (S50.Rec.arc r a v).trace ⊆ (S50.Rec.loop r).trace := by
  obtain ⟨hp, -, -, -, -, -, -, hi, -, hl, -, -⟩ := h.1
  obtain ⟨hs, ht, -⟩ := P639.label_arc hp hl (P170.measurable_closureExtension _)
    (closure_cont _) (closure_inj hi) a hv
  exact ⟨hs, (record_cell h).rim ▸ ht⟩

end CriticalFK.P635

#print axioms CriticalFK.P635.record_cell
#print axioms CriticalFK.P635.record_arc
