import CriticalFK.P1309Layer

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P1309
open S10 P801 P1171 P1081 P1183 P201

/-- A connected set in the complement of a layer lies in one enumerated cell. -/
theorem subset_one_cell {U E : Window} {A : Layer}
    (hne : (points E).Nonempty) (hc : IsPreconnected (points E))
    (hs : points E ⊆ points U \ A.trace) :
    ∃ i, CellIndex U A i ∧ E ≤ cell U A i := by
  obtain ⟨z, hz⟩ := hne
  obtain ⟨i, hi⟩ := P202.exists_cell (hs hz)
  have hn := P202.index_of_mem hi
  refine ⟨i, hn, ?_⟩
  have hcc := hc.subset_connectedComponentIn hz hs
  rw [P202.points_cell hn] at hi
  intro w hw
  change w ∈ points (cell U A i)
  rw [P202.points_cell hn, connectedComponentIn_eq hi]
  exact hcc hw

/-- Containment survives inversion, also when the restored point is in the cell. -/
theorem cell_return (D : SphereSample) {a : ℂ}
    (ha : pt a ∉ closure (D.wall.side D.side)) {E : Window}
    (hE : CellShape D.wall D.side E) {A B : Layer}
    (ht : (backLayer D ha B).trace = A.trace)
    (hm : (points (cellMoved D a E)).Nonempty →
      ∃ j, CellIndex (smp D ha).U B j ∧ cellMoved D a E ≤ cell (smp D ha).U B j)
    (hne : (points E).Nonempty) : ∃ i, CellIndex D.U A i ∧ E ≤ cell D.U A i := by
  have he := (moved_shape D ha hE).1
  have hsub : E ≤ D.U := by
    rcases hE with rfl | ⟨W, s, hW, hpW, hWsub, rfl⟩
    · exact bot_le
    · intro z hz
      change z ∈ points (sideWindow D.wall D.side)
      change z ∈ points (sideWindow W s) at hz
      rw [P206.points_side] at hz ⊢
      exact hWsub hz
  have hfw : ∀ z ∈ points E, fw a z ∈ points (cellMoved D a E) := by
    intro z hz
    rw [he]
    exact (moved_ne a E (fw_mem D ha (hsub hz)).2).2 (by rwa [fw, bk_inv])
  obtain ⟨z, hz⟩ := hne
  obtain ⟨j, hj, hcell⟩ := hm ⟨fw a z, hfw z hz⟩
  have hc : IsPreconnected (points E) := by
    rcases hE with rfl | ⟨W, s, hW, hpW, hWsub, rfl⟩
    · exact isPreconnected_empty
    · rcases P202.side_dirichlet hW hpW s with h | h
      · exact (dirichlet_iff1.1 h).1.isPreconnected
      · exact (dirichlet_iff2.1 h).1.isPreconnected
  refine subset_one_cell ⟨z, hz⟩ hc fun w hw => ⟨hsub hw, ?_⟩
  intro hwA
  have hwB : fw a w ∈ B.trace := (tr_mem (chart D ha) (hsub hw)).1 (ht.symm ▸ hwA)
  have hnot := P202.cell_le (smp D ha).U B j (hcell (hfw w hw))
  have hoff : fw a w ∈ points (P202.offL (smp D ha).U B) := hnot
  rw [P202.points_offL] at hoff
  exact hoff.2 hwB

theorem layerReturn_of : LayerReturn := by
  intro hF D hp a ha E hsh hm
  filter_upwards [hsh, hm, trace_back hF D hp ha] with ω hs hmω ht
  exact cell_return D ha hs ht hmω

#print axioms layerReturn_of
end CriticalFK.P1309
