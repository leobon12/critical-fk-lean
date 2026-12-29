import CriticalFK.P1312Ports

/-! P1312: the interfaces of a bridge, a ring and a slice of a ring lie in their cells. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1312
open I01 S03 ST1 P872

variable {x : PalmSample}

/-- Slices of the ring of a jump. -/
theorem panel_of {p : MosaicPiece x} {z e} (hc : ∀ t u, p.request ≠ .central t u)
    (hb : p.before = some z) (he : p.events = [e]) : p.panel = facePanel x.2.1 z e := by
  unfold MosaicPiece.panel
  split
  · next h => exact absurd h (hc _ _)
  · simp [hb, he]

/-- The three jumps: a bridge, a whole ring, a slice of a ring. -/
theorem jump_piece {p : MosaicPiece x} {n : S12.Address} {l : ℕ} {z e} {ε : ℚ}
    (hq : p.request = .bridge n ε ∨ (p.request = .face n ε ∧ ∃ s runs, e.step = .face s runs) ∨
      ∃ t u, p.request = .chunk n ε t u)
    (hb : p.before = some z) (hev : p.events = [e]) (ha : p.after = some e.after)
    (hz : mosaicState x n l = some z) (he : (mosaicTrace x n)[l]? = some e)
    {L} (hL : L ∈ p.outputs ∨ L ∈ p.inputs) {a} (haL : a ∈ L) : Lies _ p.cell a.1 := by
  obtain ⟨c, hc⟩ := caller_of_state (x := x) (n := n) (l := l) (by rw [hz]; rfl)
  obtain ⟨z1, h1, hv, hx, -⟩ := step_data hc he
  cases hz.symm.trans h1
  have hP : p.panel = facePanel x.2.1 z e := panel_of (by
    intro t u h; rcases hq with h' | ⟨h', -⟩ | ⟨_, _, h'⟩ <;> rw [h'] at h <;> cases h) hb hev
  have hout : ∀ o, a ∈ p.panel.interface p.outerStart p.outerStop o → ∃ i,
      p.outerStart ≤ (facePanel x.2.1 z e).baseIndex i ∧
      (facePanel x.2.1 z e).baseIndex i < p.outerStop ∧
      (facePanel x.2.1 z e).label i = some a.1 := by
    intro o h; rw [hP] at h; exact interface_mem h
  -- outputs
  have hO : L ∈ p.outputs → (∀ ε, p.request ≠ .bridge n ε) ∧ ∃ i,
      p.outerStart ≤ (facePanel x.2.1 z e).baseIndex i ∧
      (facePanel x.2.1 z e).baseIndex i < p.outerStop ∧
      (facePanel x.2.1 z e).label i = some a.1 := by
    intro h
    rcases hq with hq | ⟨hq, -⟩ | ⟨t, u, hq⟩
    · simp [MosaicPiece.outputs, hq] at h
    all_goals
      refine ⟨fun ε h => (by rw [hq] at h; cases h), ?_⟩
      simp only [MosaicPiece.outputs, hq, ha, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact hout _ (List.mem_filter.mp haL).1
      · exact hout _ haL
  -- inputs
  have hB : L ∈ p.inputs → p.request = .bridge n ε → Lies _ (activeEdgeTrace z) a.1 := by
    intro h hq'
    have h' : L ∈ (z.freshSides (e.after.disk.boundary ++ e.child.boundary)).map
        fun l => l.map fun a => (a.1, 0) := by
      simpa only [MosaicPiece.inputs, hq', hb, hev, List.head?_cons] using h
    obtain ⟨l', hl', rfl⟩ := List.mem_map.1 h'
    obtain ⟨a', ha', rfl⟩ := List.mem_map.1 haL
    obtain ⟨h2, h3⟩ := fresh_mem hl' ha'
    rw [List.mem_append, not_or] at h2
    exact (step_leave hx hv (frame_boundary hc hz (P874.valid_pos hv.1) h3) h2.1 h2.2).1
  have hI : (∀ ε, p.request ≠ .bridge n ε) → L ∈ p.inputs → p.holdsRoot ∧ Lies _ (activeEdgeTrace z) a.1 ∧
      ∀ s runs, e.step = .face s runs → (∃ i : Fin (facePanel x.2.1 z e).length, i.val = 0) ∧
      ∀ i : Fin (facePanel x.2.1 z e).length, i.val = 0 →
        ∃ v', (facePanel x.2.1 z e).label i = some v' ∧
        ∀ A, Lies (representative x.2.1.1.1) A v' → Lies (representative x.2.1.1.1) A a.1 := by
    intro hnb h
    have h' : L ∈ if p.holdsRoot then
        z.freshSides (e.after.disk.boundary ++ e.child.boundary) else [] := by
      rcases hq with hq | ⟨hq, -⟩ | ⟨t, u, hq⟩
      · exact absurd hq (hnb ε)
      all_goals simpa only [MosaicPiece.inputs, hq, hb, hev, List.head?_cons] using h
    split_ifs at h' with hr
    · obtain ⟨h2, h3⟩ := fresh_mem h' haL
      rw [List.mem_append, not_or] at h2
      exact ⟨hr, step_leave hx hv (frame_boundary hc hz (P874.valid_pos hv.1) h3) h2.1 h2.2⟩
    · simp at h'
  rcases hq with hq | ⟨hq, s, runs, hs⟩ | ⟨t, u, hq⟩
  · have hcell : p.cell = activeEdgeTrace z := by
      unfold MosaicPiece.cell; rw [hq]; simp [hb]
    rw [hcell]
    rcases hL with hL | hL
    · exact absurd hq ((hO hL).1 ε)
    · exact hB hL hq
  · have hcell : p.cell = (facePanel x.2.1 z e).slice 0 (facePanel x.2.1 z e).outer := by
      rw [← hP]; unfold MosaicPiece.cell; rw [hq]
    rw [hcell]
    rcases hL with hL | hL
    · obtain ⟨-, i, -, -, h3⟩ := hO hL
      exact panel_label hx (Nat.zero_le _) (panel_bound hs i) h3
    · obtain ⟨-, -, h2⟩ := hI (fun _ h => by rw [hq] at h; cases h) hL
      obtain ⟨⟨i, hi⟩, h3⟩ := h2 s runs hs
      obtain ⟨v', h4, h5⟩ := h3 i hi
      exact h5 _ (panel_label hx (Nat.zero_le _) (panel_bound hs i) h4)
  · have hcell : p.cell = (facePanel x.2.1 z e).slice p.outerStart p.outerStop := by
      rw [← hP]; unfold MosaicPiece.cell; rw [hq]
    rw [hcell]
    rcases hL with hL | hL
    · obtain ⟨-, i, h1, h2, h3⟩ := hO hL
      exact panel_label hx h1 h2 h3
    · obtain ⟨hr, -, h2⟩ := hI (fun _ h => by rw [hq] at h; cases h) hL
      have hr' : ∃ i : Fin (facePanel x.2.1 z e).length, i.val = 0 ∧
          p.outerStart ≤ (facePanel x.2.1 z e).baseIndex i ∧
          (facePanel x.2.1 z e).baseIndex i < p.outerStop := by
        rw [← hP]; simpa only [MosaicPiece.holdsRoot, hq] using hr
      obtain ⟨i, hi, h3, h4⟩ := hr'
      cases hs : e.step with
      | bridge s j =>
        have hE : facePanel x.2.1 z e = emptyPanel _ := by unfold facePanel; rw [hs]
        have : (facePanel x.2.1 z e).length = 0 := by rw [hE]; rfl
        exact absurd i.isLt (by omega)
      | face s runs =>
        obtain ⟨v', h5, h6⟩ := (h2 s runs hs).2 i hi
        exact h6 _ (panel_label hx h3 h4 h5)

end CriticalFK.P1312
