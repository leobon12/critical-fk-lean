import CriticalFK.P489Track

/-! P489: the vertices of the frontiers of a run in terms of `S48.OccAt`; the last state of a vertex; values on the whole
disk with the values at leaving vertices and at the ends of ring links. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P489
open S03 Function I01 S08 S48 F14 R

theorem vertex_face {n : ℕ+} (σ : ST1.Rotation n) (a : ST1.Dart n) :
    (ST1.vertexGraph σ).connectedComponentMk (ST1.faceRotation σ (ST1.edgeFlip n a)) =
      (ST1.vertexGraph σ).connectedComponentMk a := by
  rw [P160.face_flip]
  by_cases h : σ.symm a = a
  · rw [h]
  · refine SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable ⟨h, .inl ?_⟩)
    exact σ.apply_symm_apply a

theorem vertex_vt (D : Filling) : VT D.2 (dartVertex D) := by
  obtain ⟨p, D⟩ := D
  rcases D with u | T
  · exact fun a => a.elim0
  · exact turn_vt (T := ⟨p, .inr T⟩) fun a => vertex_face _ a

variable {x : FDisk} {b : SideLengths} {w : List Step} {l : List (Piece x.1)} {c : ℕ → SideLengths} {E : ℕ → Piece x.1}

theorem occ_iff (h : Track x.1 (wholePiece x.1) b w l c E) {i : ℕ} {o : Occurrence} {a : DiskDart x.1.2} :
    OccAt x b w i o a ↔ i ≤ w.length ∧ o.height ≤ (c i).get o.side ∧
      (boundaryDart (E i).filling.2 (occSlot (c i) o)).map (E i).dart = some a := by
  have hv : ∀ c : SideLengths, o.Valid c.left c.right ↔ o.height ≤ c.get o.side := fun c => by
    obtain ⟨s, m⟩ := o; cases s <;> simp [Occurrence.Valid, SideLengths.get]
  constructor
  · rintro ⟨c', l', E', h1, h2, h3, h4, h5⟩
    have hi := lens_le h1
    obtain rfl := Option.some.inj ((h.lens hi).symm.trans h1)
    obtain rfl := run_unique h3 (h.run i hi)
    obtain rfl : E i = E' := by simpa using h4
    exact ⟨hi, (hv _).1 h2, h5⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨c i, _, E i, h.lens h1, (hv _).2 h2, h.run i h1, by simp, h3⟩

theorem occ_at (h : Track x.1 (wholePiece x.1) b w l c E) {i : ℕ} {o : Occurrence} {a : DiskDart x.1.2}
    (ho : OccAt x b w i o a) {β : Type*} (s : DiskDart x.1.2 → β) : At (E i).filling (s ∘ (E i).dart) (occSlot (c i) o) (s a) := by
  obtain ⟨-, -, h3⟩ := (occ_iff h).1 ho
  obtain ⟨y, h4, rfl⟩ := Option.map_eq_some_iff.1 h3
  exact ⟨y, h4, rfl⟩

theorem track_turn (h : Track x.1 (wholePiece x.1) b w l c E) {β : Type*} {s : DiskDart x.1.2 → β} (hs : Turn x.1 s) {i : ℕ}
    (hi : i ≤ w.length) : Turn (E i).filling (s ∘ (E i).dart) := by
  induction i with
  | zero => rw [h.start]; exact hs
  | succ i ih =>
    obtain ⟨C, E', -, h1, h2, -, h3⟩ := h.step i hi
    have := (attach_cut (h.per i (by omega)) h2 h3 (ih (by omega))).turn
    rw [h1]; exact this

theorem occ_next (h : Track x.1 (wholePiece x.1) b w l c E) {i : ℕ} (hi : i < w.length) {o : Occurrence}
    {E' : Piece (E i).filling} (hE : E (i+1) = (E i).under E') (ho : o.height ≤ (c (i+1)).get o.side) {β : Type*}
    (s : DiskDart x.1.2 → β) {v : β} (hv : At E'.filling (s ∘ (E i).dart ∘ E'.dart) (occSlot (c (i+1)) o) v) :
    ∃ a, OccAt x b w (i+1) o a ∧ s a = v := by
  have h1 := fun a => occ_iff h (i := i+1) (o := o) (a := a)
  have h2 : At (E (i+1)).filling (s ∘ (E (i+1)).dart) (occSlot (c (i+1)) o) v := by
    generalize E (i+1) = F at hE
    subst hE; exact hv
  obtain ⟨y, h3, h4⟩ := h2
  exact ⟨_, (h1 _).2 ⟨hi, ho, by rw [h3]; rfl⟩, h4⟩

/-- The last state of a vertex: the end of the run, or a bridge which cuts it off. -/
theorem home (h : Track x.1 (wholePiece x.1) b w l c E) : ∀ n i, i + n = w.length → ∀ o a, OccAt x b w i o a →
    ∃ s, i ≤ s ∧ s ≤ w.length ∧ (∀ m, i ≤ m → m ≤ s → ∃ o' a', OccAt x b w m o' a' ∧ dartVertex _ a' = dartVertex _ a) ∧
      (s = w.length ∨ ∃ o' a' j, OccAt x b w s o' a' ∧ dartVertex _ a' = dartVertex _ a ∧
        w[s]? = some (.bridge o'.side j) ∧ (c s).get o'.side ≤ o'.height + j) := by
  have hself : ∀ i o a, OccAt x b w i o a → ∀ m, i ≤ m → m ≤ i → ∃ o' a', OccAt x b w m o' a' ∧ dartVertex _ a' = dartVertex _ a := by
    intro i o a ho m h1 h2
    obtain rfl := le_antisymm h1 h2
    exact ⟨o, a, ho, rfl⟩
  intro n
  induction n with
  | zero => intro i hi o a ho; exact ⟨i, le_rfl, by omega, hself i o a ho, .inl (by omega)⟩
  | succ n ih =>
    intro i hi o a ho
    have hi' : i < w.length := by omega
    obtain ⟨C, E', -, e2, e3, -, e4⟩ := h.step i hi'
    have hv := track_turn h (vertex_vt x.1).turn hi'.le
    rcases attach_move (h.per i hi'.le) e3 e4 hv o _ ((occ_iff h).1 ho).2.1 (occ_at h ho _) with ⟨h1, h2⟩ | h2 | ⟨j, h1, h2⟩
    · obtain ⟨a₁, k1, k2⟩ := occ_next h hi' e2 h1 _ h2
      obtain ⟨s, m1, m2, m3, m4⟩ := ih (i+1) (by omega) o a₁ k1
      rw [k2] at m3 m4
      refine ⟨s, by omega, m2, fun m q1 q2 => ?_, m4⟩
      rcases Nat.lt_or_ge i m with q3 | q3
      · exact m3 m q3 q2
      · exact hself i o a ho m q1 q3
    · obtain ⟨a₁, k1, k2⟩ := occ_next (o := ⟨o.side.other, (c (i+1)).get o.side.other⟩) h hi' e2 le_rfl _ h2
      obtain ⟨s, m1, m2, m3, m4⟩ := ih (i+1) (by omega) _ a₁ k1
      rw [k2] at m3 m4
      refine ⟨s, by omega, m2, fun m q1 q2 => ?_, m4⟩
      rcases Nat.lt_or_ge i m with q3 | q3
      · exact m3 m q3 q2
      · exact hself i o a ho m q1 q3
    · exact ⟨i, le_rfl, by omega, hself i o a ho, .inr ⟨o, a, j, ho, rfl, by rw [List.getElem?_eq_getElem hi', h1], h2⟩⟩

end CriticalFK.P489
