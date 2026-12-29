import CriticalFK.P1351
import CriticalFK.P490Flag
import CriticalFK.P874Ring

/-! P1352: a child of perimeter zero is its anchor point, which lies in the exposed operation. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1352
open I01 S03 ST1 P656

variable {n : ℕ+} {M : Decorated n}

/-- A disk without perimeter has no darts, so its cell is its anchor point. -/
theorem cell_point {D : EmbeddedDisk M} (h : D.filling.1 = 0) : D.cell ⊆ {D.point} := by
  rintro y ((hy | hy) | ⟨-, hy⟩)
  · obtain ⟨t, ⟨a, -⟩, -⟩ := mem_iUnion₂.mp hy
    exact absurd h (P872.disk_pos a)
  · obtain ⟨a, -⟩ := mem_iUnion.mp hy
    exact absurd h (P872.disk_pos a)
  · exact hy

theorem flag_side (q : TutteTriangle M) :
    (triangleFlag M q).2 = decide ((triangleFlag M q).1.1 ∉ M.2) := by
  unfold triangleFlag
  split_ifs with h
  · exact h
  · have h2 : (seam M q.out).2 = !q.out.2 := by
      unfold seam; split_ifs <;> simp [across]
    rw [h2, P872.seam_edge]
    revert h
    cases q.out.2 <;> cases decide (q.out.1.1 ∉ M.2) <;> simp

/-- The first vertex of a base is on the base. -/
theorem origin_mem (q : TutteTriangle M) : sideOrigin M (.inr q) ∈ tutteSideTrace M (.inr q) := by
  refine Or.inr ⟨_, ?_, rfl⟩
  have h := flag_side q
  change barycentric (triangleCorner (if (triangleFlag M q).2 then 2 else 0))
    (if (triangleFlag M q).1.1 ∈ M.2 then 2 else 0) = 0
  rw [P490.bary_corner, h]
  by_cases hb : (triangleFlag M q).1.1 ∈ M.2 <;> simp [hb]

/-- Both ends of the active edge are on its trace. -/
theorem bridge_ends {z : PeelState M} {D E : EmbeddedDisk M} (hz : P872.Exact z.disk)
    (h : EmbeddedBridge z D E) :
    (D.filling.1 = 0 → D.point ∈ activeEdgeTrace z) ∧
    (E.filling.1 = 0 → E.point ∈ activeEdgeTrace z) := by
  obtain ⟨e, ⟨hf, -, hc, hr⟩, -, -, -, -, h0, h1⟩ := h
  obtain ⟨q, hq⟩ := P872.uncrossed hz (b := e (.inr false)) fun h => (hc _).mpr h
  have ht : z.disk.dart (e (.inr true)) = tutteFlip M (z.disk.dart (e (.inr false))) := by
    rw [← hz.1, ← hf]; rfl
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine P872.active_trace hr ?_
    rw [h0 h, ht, hq, ← P872.base_flip]
    exact origin_mem _
  · refine P872.active_trace hr ?_
    rw [h1 h, hq]
    exact origin_mem _

theorem Gap3_of : CriticalFK.P1175.Gap3 := by
  intro k x z a hz ha h0 y hy
  obtain rfl : y = a.child.point := cell_point h0 hy
  have ha' := ha
  obtain ⟨hv, -, -, -, h⟩ := ha'
  cases hs : a.step with
  | bridge s j =>
    cases hi : a.instruction with
    | face => rw [hs, hi] at h; exact h.elim
    | bridge s' j' q =>
      rw [hs, hi] at h
      obtain ⟨-, -, -, h, -⟩ := h
      simp only [exposedOperation, hs]
      split_ifs at h
      · exact (bridge_ends hz h).1 h0
      · exact (bridge_ends hz h).2 h0
  | face s runs =>
    cases hi : a.instruction with
    | bridge => rw [hs, hi] at h; exact h.elim
    | face s' d r c =>
      rw [hs, hi] at h
      obtain ⟨-, -, ⟨-, -, -, e₀, h1, -, -, -, -, i, t, ht, -, hp⟩, -⟩ := h
      obtain ⟨e, he, ho, hm⟩ := P1351.panel_face hs ha
      obtain ⟨T, r, hT⟩ := valid_rooted hv
      have hring := P1351.ring_unique rfl rfl _ (hT.join hv.1 h1) (hT.join hv.1 he.1)
        (i, (runWord s runs)[i])
      have hring := r.symm.injective hring
      simp only [exposedOperation, hs]
      refine Or.inl (mem_iUnion₂.mpr ⟨t, (hm _ _ t).2
        ⟨i, Nat.zero_le _, ?_, t, hring ▸ ht, rfl⟩, ?_⟩)
      · have hc := ((List.take_sublist (i.val+1) (runWord s runs)).count_le true).trans
          (P874.count_runWord s runs).le
        have hpos : 0 < runs.length := by
          by_contra hn
          have : runs = [] := List.length_eq_zero_iff.mp (by omega)
          subst this
          have := i.isLt
          cases s <;> simp [runWord] at this
        rw [ho]
        unfold P1351.baseAt
        split_ifs <;> omega
      · rw [hp h0]
        exact ⟨_, rfl⟩

end CriticalFK.P1352
#print axioms CriticalFK.P1352.Gap3_of
