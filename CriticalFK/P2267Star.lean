import CriticalFK.P2239Disk
import CriticalFK.P911Cell

/-! P2267: a piece which uses up a base near Z belongs to the block. The middle of the base lies in the cell of the piece (`base_cell`), so the tile lies in its star, and `Scene.Covers` gives the block (`near_member`). -/
noncomputable section
open Set IGBlueprint
open scoped Classical
namespace CriticalFK.P2267
open I01 S03 P1856 P2051 P872 P873 P2129
open P865 (Adm request_eq isRing)

/-- The middle of the base. -/
theorem mid_trace {n : ℕ+} (M : ST1.Decorated n) (t : ST1.Flag n) : ST1.flagInclusion M.1.val t (ST1.triangleCorner 1) ∈ tutteSideTrace M (bs M t) := by
  have h := P911.corner_trace M (triangleOf M t)
  rcases (P70.triangleOf_eq_iff M (triangleFlag M (triangleOf M t)) t).1 (P70.triangleOf_triangleFlag M _) with e | e
  · rw [← e] at h; exact h
  · have h2 := P911.corner_seam M (triangleFlag M (triangleOf M t))
    rw [← e] at h2
    change P490.pt M t _ ∈ _
    rw [h2]; exact h

section one
variable {x : PalmSample} {P : ℝ} {q : MosaicRequests} {m : MosaicMarks} {i : ℕ} {r : MosaicRequest}

/-- A base which is lost at a step lies on the active edge. -/
theorem lost_edge {n : S12.Address} {l : ℕ} {z e} (hx : Exact z.disk) (hv : IsPeelEvent x.2.1 z e) {t : ST1.Flag (ST4.size x.1)} (hz : mosaicState x n l = some z)
    (he : (mosaicTrace x n)[l]? = some e) (hd : bs (mp x) t ∈ At x n l) (hc : bs (mp x) t ∉ range e.child.dart) : tutteSideTrace (mp x) (bs (mp x) t) ⊆ activeEdgeTrace z := by
  obtain ⟨⟨z', hz', h1⟩, h2⟩ := (at_iff he).1 hd
  cases hz.symm.trans hz'
  rcases P2239.lost_active hx hv h1 hc h2 with h | h
  · obtain ⟨a, ha⟩ := h1
    have := active_trace (z := z) (a := a) (by rw [ha]; exact h)
    rwa [ha] at this
  · obtain ⟨a, ha⟩ := (flip_iff hx).2 h1
    have := active_trace (z := z) (a := a) (by rw [ha]; exact h)
    rw [ha] at this
    exact (base_flip (M := mp x) (triangleOf (mp x) t)) ▸ this

/-- **A base which a sweep, a terminal or a bridge uses up lies in its cell.** -/
theorem base_cell (hv : (readMosaicPiece x P q m i r).Valid P q m) (hi : q[i]? = some r) (hr : isRing r = false) {t : ST1.Flag (ST4.size x.1)}
    (h : bs (mp x) t ∈ Cons x P q m i r) : tutteSideTrace (mp x) (bs (mp x) t) ⊆ (readMosaicPiece x P q m i r).cell := by
  cases r with
  | sweep n a b =>
    obtain ⟨l, h1, h2, h3⟩ := h
    obtain ⟨z, e, hz, he, -, -⟩ := id h3
    obtain ⟨c, hc⟩ := P1118.caller_of_state hz
    obtain ⟨z', hz', hev, hx, -, -⟩ := step_data hc he
    cases hz.symm.trans hz'
    refine Subset.trans ?_ (sweep_covers hc P q m i a b h1 h2 he hz)
    by_cases hch : bs (mp x) t ∈ range e.child.dart
    · obtain ⟨b, hb⟩ := hch
      rw [← hb]
      exact (mem_edge b).trans subset_union_left
    · refine (lost_edge hx hev hz he h3 hch).trans (Subset.trans ?_ subset_union_right)
      unfold exposedOperation
      split
      · exact subset_rfl
      · exact subset_union_right
  | terminal n a =>
    obtain ⟨z, hz, b, hb⟩ := h
    have : (readMosaicPiece x P q m i (.terminal n a)).after = some z := hz
    unfold MosaicPiece.cell
    rw [request_eq, this, ← hb]
    exact mem_edge b
  | bridge n ε =>
    obtain ⟨e, he, h1, h2⟩ := h
    obtain ⟨z, e', hz, he', hb, -⟩ := P865.jump_before hi rfl hv
    cases he.symm.trans he'
    obtain ⟨c, hc⟩ := P1118.caller_of_state hz
    obtain ⟨z', hz', hev, hx, -, -⟩ := step_data hc he
    cases hz.symm.trans hz'
    unfold MosaicPiece.cell
    rw [request_eq, hb]
    exact lost_edge hx hev hz he h1 h2
  | central a b => exact absurd h (by simp [Cons])
  | fresh a => exact absurd h (by simp [Cons])
  | _ => cases hr
end one

/-- **A piece which uses up a base near Z is in the block.** -/
theorem near_member {S : Scene} {Z : Set ℂ} (hF : S.Fit) (hZ : S.Covers Z) {i : ℕ} {r : MosaicRequest} (hi : (rq S)[i]? = some r) (hr : isRing r = false) {t : Fl S}
    (h : bs S.map t ∈ Cs S i r) (ht : (S.tile t ∩ pt '' Z).Nonempty) : ∃ k, Num S k i r := by
  have hc := base_cell ((adm hF).valid i r hi) hi hr h (mid_trace S.map t)
  have hg : (finiteMosaicPieces S.real.sample S.real.scale S.code.key.requests S.real.marks)[i]? = some (pc S i r) := P1159.piece_at hi
  have hs : range (ST1.flagInclusion S.map.1.val t) ⊆ (pc S i r).cell ∪ (pc S i r).star := fun y hy =>
    .inr (mem_iUnion₂.2 ⟨t, ⟨1, hc⟩, hy⟩)
  have h1 := hZ.2 i _ hg (ht.mono (inter_subset_inter_left _ (image_mono hs)))
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 h1
  exact ⟨k, hk, hi⟩
end CriticalFK.P2267
