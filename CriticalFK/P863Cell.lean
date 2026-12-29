import CriticalFK.P38JordanEvents

/-! P863: an active cell with a Jordan boundary is a Jordan disk. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace IGBlueprint
open scoped Classical

namespace CriticalFK.P863
open S10 ST3 P38

/-- A bounded cell with a Jordan boundary is a Jordan disk. -/
theorem jordanDisk_cell {U : Window} (hU : Bornology.IsBounded (points U)) {A : Layer} {n : ℕ}
    (hn : CellIndex U A n) (h : JordanTrace (windowBoundary (cell U A n))) :
    JordanDisk (onSphere (cell U A n)) := by
  have hb : Bornology.IsBounded (points (cell U A n)) := hU.subset (P202.cell_le' U A n)
  have hc : IsConnected (points (cell U A n)) := by
    rw [P202.points_cell hn]
    exact isConnected_connectedComponentIn_iff.2 hn.1
  refine Lib.N46_1.jordanDisk_pt (cell U A n).isOpen hc hb ?_
  obtain ⟨η, hη, he⟩ := h
  have he' : range η = pt '' frontier (points (cell U A n)) :=
    he.trans (frontier_onSphere_of_bounded hb)
  let e : LoopCircle ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
  have hv : ∀ x, pt (value (η x)) = η x := fun x => by
    obtain ⟨z, -, hz⟩ := he' ▸ mem_range_self x
    rw [← hz]
    rfl
  have hvc : Continuous fun x => value (η x) := by
    rw [(OnePoint.isOpenEmbedding_coe (X := ℂ)).isInducing.continuous_iff]
    exact η.continuous.congr fun x => (hv x).symm
  let γ : ℂ → ℂ := fun z => if hz : z ∈ Metric.sphere (0 : ℂ) 1 then
    value (η (e.symm ⟨z, hz⟩)) else 0
  have hγ : ∀ z : Circle, γ z = value (η (e.symm z)) := fun z => dite_eq_left z.2
  refine ⟨γ, ?_, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (hvc.comp e.symm.continuous).congr fun z => (hγ z).symm
  · intro z hz w hw hzw
    have h1 := (hγ ⟨z, hz⟩).symm.trans (hzw.trans (hγ ⟨w, hw⟩))
    have h2 := (hv _).symm.trans ((congrArg pt h1).trans (hv _))
    exact congrArg Subtype.val (e.symm.injective (hη h2))
  · ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      have h1 : η (e.symm ⟨w, hw⟩) ∈ pt '' frontier (points (cell U A n)) :=
        he' ▸ mem_range_self _
      obtain ⟨z, hz, hz'⟩ := h1
      rw [hγ ⟨w, hw⟩, ← hz']
      exact hz
    · intro hz
      obtain ⟨x, hx⟩ : pt z ∈ range η := he' ▸ mem_image_of_mem pt hz
      refine ⟨e x, (e x).2, ?_⟩
      rw [hγ, e.symm_apply_apply, hx]
      rfl

end CriticalFK.P863
