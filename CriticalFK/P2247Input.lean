import CriticalFK.P2247Two
import CriticalFK.P2247Mate
import CriticalFK.P1685Slots
import CriticalFK.P1802Head

/-! P2247: what stands in the raw inputs of a jump (`fresh_active`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2247
open I01 S03 P1856 P2051 P2129
open P865 (request_eq isRing jump_before ring_jump)
variable {S : Scene}

/-- What stands in the inputs of a jump. -/
theorem fresh_active {z : PeelState S.map} {e : PeelEvent S.map} (h : IsPeelEvent S.real.sample.2.1 z e) {y v d : ℕ} (hv : (v,d) ∈ ((z.freshSides (e.after.disk.boundary ++ e.child.boundary))[y]?).getD []) :
    v ∈ z.disk.boundary ∧ v ∉ e.after.disk.boundary ∧ v ∉ e.child.boundary ∧ (v = z.frame.active → d = 0) := by
  obtain ⟨-, h1, h2⟩ := (fresh_iff z _ y v d).1 hv
  rw [List.mem_append, not_or] at h2
  refine ⟨?_, h2.1, h2.2, fun h3 => ?_⟩
  · rw [← P866.slots_boundary h.1]
    unfold S08.SlotFrame.slots
    rcases P1649.mem_sideLabels.1 h1 with ⟨-, h4⟩ | ⟨g, -, h4⟩
    · rw [h4]; simp
    · have := List.mem_of_getElem? h4
      revert this; cases P1793.sd y <;> simp +contextual [S08.SlotFrame.sideList]
  · rcases P1649.mem_sideLabels.1 h1 with ⟨h4, -⟩ | ⟨g, -, h4⟩
    · exact h4
    · exact absurd h3 (P1649.active_side h.1.2.1 h4)

end CriticalFK.P2247
