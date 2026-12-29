import CriticalFK.P208Arms

noncomputable section
open Set Filter Topology
open IGBlueprint hiding Wall
namespace CriticalFK.P208
open S10

/-- The rest of a Jordan wall has positive clearance from an interior
point of a directed arc. Thus the full wall and that arc have the same
trace germ, including when the full wall passes through infinity. -/
theorem directedOn_trace_germ {W : Wall} (hW : W.Valid) {a : Curve}
    (ha : S10.DirectedOn W a) {z : Sph} (hz : z ∈ a.openTrace) :
    ∃ N : Region, IsOpen N ∧ z ∈ N ∧
      W.loop.trace ∩ N = a.trace ∩ N := by
  let b := complementaryArm W a
  obtain ⟨hb, hb0, hb1, hcover, hd⟩ := complementaryArm_spec hW ha
  have hi := (directedOn_simple hW ha).1
  have hz0 : z ≠ a.start := by
    rintro rfl
    obtain ⟨t, ht, he⟩ := hz
    exact ht.1.ne' (hi ⟨ht.1.le, ht.2.le⟩ ⟨le_rfl, zero_le_one⟩ he)
  have hz1 : z ≠ a.finish := by
    rintro rfl
    obtain ⟨t, ht, he⟩ := hz
    exact ht.2.ne (hi ⟨ht.1.le, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩ he)
  have hzb : z ∉ b.trace := by
    rintro ⟨t, ht, rfl⟩
    rcases eq_or_lt_of_le ht.1 with h | h
    · exact hz1 (by rw [← h]; exact hb0)
    · rcases eq_or_lt_of_le ht.2 with h' | h'
      · exact hz0 (by rw [h']; exact hb1)
      · exact disjoint_left.mp hd hz ⟨t, ⟨h, h'⟩, rfl⟩
  have hc : IsClosed b.trace :=
    (isCompact_Icc.image (Lib.N17_2Window.continuous_run b)).isClosed
  refine ⟨b.traceᶜ, hc.isOpen_compl, hzb, ?_⟩
  change W.loop.trace ∩ b.traceᶜ = a.trace ∩ b.traceᶜ
  rw [← hcover]
  ext x
  simp only [mem_inter_iff, mem_union, mem_compl_iff]
  tauto

/-- Shared directed records identify the entire wall trace locally, not
just a subset of the wall trace. -/
theorem common_directed_trace_germ {W V : Wall} (hW : W.Valid) (hV : V.Valid)
    {a : Curve} (haW : S10.DirectedOn W a) (haV : S10.DirectedOn V a)
    {z : Sph} (hz : z ∈ a.openTrace) :
    ∃ N : Region, IsOpen N ∧ z ∈ N ∧
      W.loop.trace ∩ N = V.loop.trace ∩ N := by
  obtain ⟨M, hM, hzM, heM⟩ := directedOn_trace_germ hW haW hz
  obtain ⟨N, hN, hzN, heN⟩ := directedOn_trace_germ hV haV hz
  refine ⟨M ∩ N, hM.inter hN, ⟨hzM, hzN⟩, ?_⟩
  calc
    W.loop.trace ∩ (M ∩ N) = (W.loop.trace ∩ M) ∩ N := (inter_assoc _ _ _).symm
    _ = (a.trace ∩ M) ∩ N := by rw [heM]
    _ = (a.trace ∩ N) ∩ M := by ext x; simp only [mem_inter_iff]; tauto
    _ = (V.loop.trace ∩ N) ∩ M := by rw [heN]
    _ = V.loop.trace ∩ (M ∩ N) := by ext x; simp only [mem_inter_iff]; tauto

end CriticalFK.P208
