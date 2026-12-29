import CriticalFK.P1163Plan
import CriticalFK.P865Births
import CriticalFK.P865Birth

/-! P1578: which piece of an admissible mosaic holds a flag which one step of a named caller takes off. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1578
open I01 S03 P873 P872 P865

variable {x : PalmSample} {P : ℝ} {m : MosaicMarks} {q : MosaicRequests}

abbrev rng (x : PalmSample) (t : ST1.Flag (ST4.size x.1)) :=
  range (ST1.flagInclusion (ST1.representative x.2.1.1.1).1.val t)

theorem slice_whole {n : ℕ+} {M : ST1.Decorated n} {r : RingPanel M} {lo hi : ℕ} {t : ST1.Flag n}
    (h : ST1.flagInclusion M.1.val t P874.centre ∈ r.slice lo hi) :
    range (ST1.flagInclusion M.1.val t) ⊆ r.slice lo hi := by
  obtain ⟨t', ht, p, hp⟩ := mem_iUnion₂.mp h
  obtain rfl := (P874.centre_flag hp.symm).2
  exact fun _ hy => mem_iUnion₂.mpr ⟨_, ht, hy⟩

theorem disk_whole {n : ℕ+} {M : ST1.Decorated n} {D : EmbeddedDisk M} (hD : Exact D) {t : ST1.Flag n}
    (h : ST1.flagInclusion M.1.val t P874.centre ∈ D.cell) :
    range (ST1.flagInclusion M.1.val t) ⊆ D.cell :=
  hD.good.range_subset (hD.good.centre_iff h)

theorem exposed_whole {k : ℕ} {y : FiniteSample k} {z : PeelState (ST1.representative y.1.1)} {e}
    {t : ST1.Flag (ST4.size k)}
    (h : ST1.flagInclusion (ST1.representative y.1.1).1.val t P874.centre ∈ exposedOperation y z e) :
    range (ST1.flagInclusion (ST1.representative y.1.1).1.val t) ⊆ exposedOperation y z e := by
  unfold exposedOperation at h ⊢
  split at h
  · exact (P874.edge_centre h).elim
  · rcases h with h | h
    · exact (slice_whole h).trans subset_union_left
    · exact (P874.edge_centre h).elim

/-- A piece with the centre of a flag contains the flag, holds triangles and is not fresh. -/
theorem piece_whole {i : ℕ} {r : MosaicRequest} (hc0 : ¬ IsCentral r)
    (hv : (readMosaicPiece x P q m i r).Valid P q m) {t}
    (h : ST1.flagInclusion (ST1.representative x.2.1.1.1).1.val t P874.centre ∈ (readMosaicPiece x P q m i r).cell) :
    rng x t ⊆ (readMosaicPiece x P q m i r).cell ∧ P1163.holds r = true := by
  obtain ⟨c, hc⟩ := caller_of hv hc0
  have jump : isRing r = true → rng x t ⊆ (readMosaicPiece x P q m i r).cell := by
    intro hr
    obtain ⟨-, e, z, side, runs, -, -, -, -, -, -, -, -, h1 | ⟨-, -, h1⟩⟩ := ring_read hr hv <;>
    · rw [h1] at h ⊢; exact slice_whole h
  cases r with
  | central t u => exact (hc0 ⟨t, u, rfl⟩).elim
  | fresh a => exact h.elim
  | face a ε => exact ⟨jump rfl, rfl⟩
  | chunk a ε t u => exact ⟨jump rfl, rfl⟩
  | bridge a ε =>
    exfalso
    obtain ⟨e, z, -, -, -, -, h1⟩ := jump_read hc rfl rfl hv
    obtain ⟨e', s, k, -, hs, -, he'⟩ := bridge_kind hv
    rcases h1 with ⟨-, h1⟩ | ⟨s', runs, h1, -⟩
    · rw [h1] at h; exact P874.edge_centre h
    · unfold MosaicPiece.cell at h
      rw [request_eq] at h
      cases hb : (readMosaicPiece x P q m i (.bridge a ε)).before with
      | none => rw [hb] at h; exact h
      | some w => rw [hb] at h; exact P874.edge_centre h
  | terminal a u =>
    refine ⟨?_, rfl⟩
    change _ ∈ ((mosaicState x a (requestStep x P q m a u)).map (·.disk.cell)).getD ∅ at h
    change rng x t ⊆ ((mosaicState x a (requestStep x P q m a u)).map (·.disk.cell)).getD ∅
    cases hz : mosaicState x a (requestStep x P q m a u) with
    | none => rw [hz] at h; exact h.elim
    | some z =>
      rw [hz] at h
      exact disk_whole (state_anti hc (Nat.zero_le _) (P874.requestState_zero hc) hz).1 h
  | sweep a u v =>
    refine ⟨?_, rfl⟩
    obtain ⟨l, e, z, h1, h2, he, hz, hy⟩ := sweep_cell hc P q m i u v h
    refine subset_trans ?_ (sweep_covers hc P q m i u v h1 h2 he hz)
    rcases hy with hy | hy
    · obtain ⟨z', -, hv', hx, -, -⟩ := step_data hc he
      exact (disk_whole (exact_event hx hv').1 hy).trans subset_union_left
    · exact (exposed_whole hy).trans subset_union_right

/-- What a piece holds belongs to its caller; the step numbers. -/
theorem piece_steps {i : ℕ} {r : MosaicRequest} (hh : P1163.holds r = true)
    (hv : (readMosaicPiece x P q m i r).Valid P q m) {t} (h : rng x t ⊆ (readMosaicPiece x P q m i r).cell) :
    (∃ u v, r = .sweep r.address u v ∧ ∃ l, (readMosaicPiece x P q m i r).first ≤ l ∧
      l < (readMosaicPiece x P q m i r).last ∧ .inl t ∈ At x r.address l) ∨
    (∃ u, r = .terminal r.address u ∧ .inl t ∈ St x r.address (readMosaicPiece x P q m i r).first) ∨
    (r.isJump = true ∧ ∃ e, (mosaicTrace x r.address)[(readMosaicPiece x P q m i r).first]? = some e ∧
      .inl t ∈ At x r.address (readMosaicPiece x P q m i r).first ∧ .inl t ∉ range e.child.dart) := by
  have hc0 : ¬ IsCentral r := by rintro ⟨_, _, rfl⟩; cases hh
  obtain ⟨c, hc⟩ := caller_of hv hc0
  have hs : (.inl t : TutteSide (ST1.representative x.2.1.1.1)) ∈ stuff (readMosaicPiece x P q m i r) :=
    Or.inr ⟨t, h, rfl⟩
  have jump : r.isJump = true → r.isJump = true ∧ ∃ e, (mosaicTrace x r.address)[(readMosaicPiece x P q m i r).first]? = some e ∧
      .inl t ∈ At x r.address (readMosaicPiece x P q m i r).first ∧ .inl t ∉ range e.child.dart := by
    intro hr
    obtain ⟨e, z, he, -⟩ := jump_read hc hr rfl hv
    have := jump_own hc hr rfl hv he hs
    exact ⟨hr, e, he, this.1, this.2⟩
  cases r with
  | central | fresh | bridge => cases hh
  | face | chunk => exact .inr (.inr (jump rfl))
  | sweep a u v => exact .inl ⟨u, v, rfl, sweep_own hc P q m i u v hs⟩
  | terminal a u => exact .inr (.inl ⟨u, rfl, stop_own hc P q m i u hs⟩)

end CriticalFK.P1578
