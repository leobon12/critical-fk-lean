import CriticalFK.P215Graph

/-! Compactness of the graph balls follows from their equality with the
closed drawn sets and the bounded caller chart. No local-set transfer or
loop-counting estimate is needed for this clause. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P215
open S10

theorem loop_trace_compact (L : ST3.Loop) : IsCompact L.trace :=
  isCompact_range (Quot.out L : ST3.ParametrizedLoop).continuous

theorem wall_side_open (W : S10.Wall) (s : Side) : IsOpen (W.side s) := by
  have ho : IsOpen W.loop.traceᶜ := (loop_trace_compact _).isClosed.isOpen_compl
  cases s
  · exact ho.connectedComponentIn
  · rw [isOpen_iff_mem_nhds]
    intro x hx
    refine Filter.mem_of_superset
      (ho.connectedComponentIn.mem_nhds (mem_connectedComponentIn hx.1))
      fun y hy => ⟨connectedComponentIn_subset _ _ hy, fun hl => hx.2 ?_⟩
    rw [S10.Wall.left, connectedComponentIn_eq hl, ← connectedComponentIn_eq hy]
    exact mem_connectedComponentIn hx.1

theorem points_sideWindow (W : S10.Wall) (s : Side) :
    points (sideWindow W s) = pt ⁻¹' W.side s :=
  ((wall_side_open W s).preimage OnePoint.continuous_coe).interior_eq

/-- An open spherical set with bounded plane coordinates cannot contain
the coordinate pole, and its closure remains in the compact plane chart. -/
theorem side_closure_subset_chart {W : S10.Wall} {s : Side}
    (hb : Bornology.IsBounded (points (sideWindow W s))) :
    closure (W.side s) ⊆ pt '' closure (points (sideWindow W s)) := by
  have hK : IsClosed (pt '' closure (points (sideWindow W s))) :=
    (hb.isCompact_closure.image OnePoint.continuous_coe).isClosed
  apply closure_minimal _ hK
  intro x hx
  by_contra hxK
  have hd : Dense (range pt) := OnePoint.denseRange_coe
  obtain ⟨y, ⟨hy, hyK⟩, z, rfl⟩ := hd.inter_open_nonempty _
    ((wall_side_open W s).sdiff hK) ⟨x, hx, hxK⟩
  apply hyK
  refine ⟨z, subset_closure ?_, rfl⟩
  rwa [points_sideWindow]

theorem graphBall_subset_chart {J : AuxiliaryField} {W : S10.Wall} {s : Side}
    (hb : Bornology.IsBounded (points (sideWindow W s)))
    (hzero : pt '' drawnHalfLayers (sideWindow W s) (baseMean W s)
      (baseField J W s) 0 = graphBall (graphAt J W s) 0) (j : ℕ) :
    graphBall (graphAt J W s) j ⊆ pt '' closure (points (sideWindow W s)) := by
  have hbase : W.loop.trace ⊆ pt '' closure (points (sideWindow W s)) := by
    rw [drawnHalfLayers_zero, graphBall_zero] at hzero
    change pt '' frontier (points (sideWindow W s)) = W.loop.trace at hzero
    rw [← hzero]
    exact image_mono frontier_subset_closure
  have hside := side_closure_subset_chart hb
  intro x hx
  obtain ⟨L, hL, _, hx⟩ := (mem_graphBall_iff _ _ _).mp hx
  rcases hL with rfl | ⟨V, hV, rfl⟩ | ⟨V, _, rfl, hV, _⟩
  · exact hbase hx
  · exact hside (subset_closure (hV.2.1 hx))
  · exact hside (hV hx).1

theorem graphBall_compact_of_identification {J : AuxiliaryField} {W : S10.Wall} {s : Side}
    (hb : Bornology.IsBounded (points (sideWindow W s)))
    (heq : ∀ j : ℕ, pt '' drawnHalfLayers (sideWindow W s) (baseMean W s)
      (baseField J W s) j = graphBall (graphAt J W s) j) (j : ℕ) :
    IsCompact (graphBall (graphAt J W s) j) := by
  rw [← heq j]
  apply IsCompact.image _ OnePoint.continuous_coe
  apply (hb.isCompact_closure).of_isClosed_subset isClosed_closure
  intro z hz
  obtain ⟨w, hw, he⟩ := graphBall_subset_chart hb (heq 0) j
    (heq j ▸ mem_image_of_mem pt hz)
  have : w = z := OnePoint.coe_injective he
  exact this ▸ hw

/-- The compactness half of L6.9 local, with only its permitted ball input. -/
theorem L6_9_compact_of (h : CriticalFK.S10.L6_9_balls) :
    ∀ᵐ J ∂auxiliaryLaw, ∀ W, Occurs (walls false J) W → ∀ s : Side,
      IsJordanWindow (sideWindow W s) → ∀ j : ℕ,
        IsCompact (graphBall (graphAt J W s) j) := by
  filter_upwards [h] with J hJ
  intro W hW s hs j
  exact graphBall_compact_of_identification hs.2 (hJ W hW s hs).1 j

end CriticalFK.P215
