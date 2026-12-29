import CriticalFK.F01RectangleCells
import CriticalFK.F01ConvexGluing

/-! Joining overlapping rectangular pieces in a topological plane chart. -/
noncomputable section
open Set Metric Topology
open IGBlueprint (Sph)

namespace CriticalFK.F01.ComplexAtlas
variable {X : Type*} [TopologicalSpace X] (A : ComplexAtlas X)

theorem glue_rectangles (T : X ≃ₜ Sph) {a b c d s t : ℝ}
    (has : a < s) (hst : s < t) (htb : t < b) (hcd : c < d)
    (L R : OpenPartialHomeomorph X ℂ) (hL : A.IsHolomorphicChart L) (hR : A.IsHolomorphicChart R)
    (hsubL : diskParameter T '' closedRect a t c d ⊆ L.source)
    (hsubR : diskParameter T '' closedRect s b c d ⊆ R.source) :
    ∃ e : OpenPartialHomeomorph X ℂ, A.IsHolomorphicChart e ∧
      e.source = diskParameter T '' openRect a b c d := by
  let C : Bool → PlaneCell (closedRect a b c d) := fun i =>
    if i then rightRectangleCell has (hst.trans htb) hcd
    else leftRectangleCell (has.trans hst) htb hcd
  let chart : Bool → OpenPartialHomeomorph X ℂ := fun i => if i then R else L
  have hc : ∀ i, A.IsHolomorphicChart (chart i) := by
    intro i
    cases i <;> simp only [chart, Bool.false_eq_true, ↓reduceIte] <;> assumption
  have hsub : ∀ i, diskParameter T '' (C i).closed ⊆ (chart i).source := by
    intro i
    cases i
    · exact hsubL
    · exact hsubR
  have hcover : closedRect a b c d ⊆ ⋃ i, (C i).region := by
    intro z _
    by_cases hz : z.re < t
    · exact mem_iUnion.mpr ⟨false, hz⟩
    · exact mem_iUnion.mpr ⟨true, lt_of_lt_of_le hst (le_of_not_gt hz)⟩
  have hne : (interior (closedRect a b c d)).Nonempty := by
    rw [closedRect_interior]
    exact openRect_nonempty (has.trans (hst.trans htb)) hcd
  obtain ⟨e, he, hs⟩ := A.glue_convex_cells T (closedRect_convex a b c d) hne
    (closedRect_compact a b c d) C hcover chart hc hsub
  exact ⟨e, he, hs.trans (by rw [closedRect_interior])⟩

end CriticalFK.F01.ComplexAtlas
