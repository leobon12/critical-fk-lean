import CriticalFK.P1312Ports

/-! P1312: terminals, slices of the central ring, and the jump of a request. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1312
open I01 S03 ST1 P872

variable {x : PalmSample}

theorem terminal_piece {p : MosaicPiece x} {n : S12.Address} {t : MosaicTime} {l : ℕ} {z}
    (hq : p.request = .terminal n t) (ha : p.after = some z) (hz : mosaicState x n l = some z)
    (hp : 0 < z.disk.filling.1)
    {L} (hL : L ∈ p.outputs ∨ L ∈ p.inputs) {a} (haL : a ∈ L) : Lies _ p.cell a.1 := by
  obtain ⟨c, hc⟩ := caller_of_state (x := x) (n := n) (l := l) (by rw [hz]; rfl)
  have hcell : p.cell = z.disk.cell := by
    unfold MosaicPiece.cell; rw [hq]; simp [ha]
  rw [hcell]
  simp only [MosaicPiece.outputs, MosaicPiece.inputs, hq, ha, List.not_mem_nil, false_or] at hL
  split_ifs at hL
  · obtain rfl := List.mem_singleton.mp hL
    exact boundary_lies (List.fst_mem_of_mem_zipIdx haL)
  refine boundary_lies (frame_boundary hc hz hp ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl
  · have h1 := List.fst_mem_of_mem_zipIdx haL
    rw [List.mem_append, List.mem_cons, List.mem_reverse, List.mem_singleton] at h1
    rcases h1 with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨.left, h⟩)
    · exact Or.inr (Or.inl h)
  · rcases side_mem haL with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨_, h⟩)

theorem central_piece {p : MosaicPiece x} {t u : MosaicTime} (hq : p.request = .central t u)
    {L} (hL : L ∈ p.outputs ∨ L ∈ p.inputs) {a} (haL : a ∈ L) : Lies _ p.cell a.1 := by
  have hP : p.panel = centralPanel x := by unfold MosaicPiece.panel; rw [hq]
  have hcell : p.cell = (centralPanel x).slice p.outerStart p.outerStop := by
    rw [← hP]; unfold MosaicPiece.cell; rw [hq]
  rw [hcell]
  simp only [MosaicPiece.outputs, MosaicPiece.inputs, hq, hP, List.mem_cons, List.not_mem_nil,
    or_false] at hL
  rcases hL with rfl | rfl <;>
  · obtain ⟨i, h1, h2, h3⟩ := interface_mem haL
    exact central_label x h1 h2 h3

/-- The jump which a request designates. -/
theorem jump_get {P : ℝ} {n : S12.Address} {ε : ℚ} {f : Bool} {r : ℕ} {j e}
    (h : mosaicJump x n P ε f r = some (j, e)) : (mosaicTrace x n)[j]? = some e ∧
      (f = true → ∃ s runs, e.step = .face s runs) := by
  unfold mosaicJump at h
  obtain ⟨i, hi, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨e', he, h⟩ := Option.bind_eq_some_iff.mp h
  cases Option.some.inj h
  refine ⟨he, fun hf => ?_⟩
  have h1 := (List.mem_filter.mp (List.mem_of_getElem? hi)).2
  rw [he] at h1
  cases hs : e.step with
  | bridge s j => simp [hs, hf] at h1
  | face s runs => exact ⟨s, runs, rfl⟩

end CriticalFK.P1312
