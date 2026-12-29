import CriticalFK.P2138
import CriticalFK.P1315Flags
import CriticalFK.P490Flag

/-! P2045: near a set which the block covers every flag stands at a place of the raw block (`seen`). The cells of the pieces cover the sphere
(`finiteMosaicAdmissible`); the centre of a flag lies on no edge, so it lies in a cell only if its triangle is one of the triangles of the piece. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2045
open I01 S03 P1856 P2138

section disk
variable {n : ℕ+} {M : ST1.Decorated n}

abbrev mid (M : ST1.Decorated n) (t : ST1.Flag n) : ST1.FlagSphere M.1.val := ST1.flagInclusion M.1.val t P1315.center

theorem mid_range {t t' : ST1.Flag n} (h : mid M t ∈ range (ST1.flagInclusion M.1.val t')) : t' = t := by
  obtain ⟨p, hp⟩ := h
  obtain rfl := P1315.incl_snd hp
  exact P1315.center_iff.1 hp

/-- The centre of a flag lies on no edge. -/
theorem mid_edge {t : ST1.Flag n} (s : TutteSide M) : mid M t ∉ tutteSideTrace M s := by
  have key : ∀ (u : ST1.Flag n) (i : Fin 3), mid M t ∉ ST1.flagInclusion M.1.val u '' {p | ST1.barycentric p i = 0} := by
    rintro u i ⟨p, hp, he⟩
    obtain rfl := P1315.incl_snd he
    exact P1315.center_pos i hp
  cases s with
  | inl u => exact key u 1
  | inr q => rintro (h | h); exacts [key _ _ h, key _ _ h]

theorem mid_corner {t u : ST1.Flag n} (i : Fin 3) : mid M t ≠ ST1.flagInclusion M.1.val u (ST1.triangleCorner i) := by
  intro h
  have h1 := P1315.incl_snd h
  have h2 := P1315.center_pos (i + 1)
  rw [h1, P490.bary_corner] at h2
  exact h2 (ite_eq_right (by clear h h1 h2; revert i; decide))

theorem seam_corner_one (u : ST1.Flag n) :
    ST1.flagInclusion M.1.val (seam M u) (ST1.triangleCorner 1) = ST1.flagInclusion M.1.val u (ST1.triangleCorner 1) := by
  refine ((P1315.incl_iff _).2 (.rel _ _ ⟨if u.1.1 ∈ M.2 then 0 else 2, ?_, rfl⟩)).symm
  change ST1.barycentric (ST1.triangleCorner 1) _ = 0
  rw [P490.bary_corner]; split_ifs <;> simp_all

/-- A flag which is a side, or the other half of one. -/
def Side (L : List (TutteSide M)) (t : ST1.Flag n) : Prop := ∃ u, (.inl u : TutteSide M) ∈ L ∧ (t = u ∨ t = seam M u)

theorem side_of {L : List (TutteSide M)} {t u : ST1.Flag n} (hu : (.inl u : TutteSide M) ∈ L) (h : triangleOf M t = triangleOf M u) : Side L t :=
  ⟨u, hu, P872.triangle_pair h.symm⟩

theorem mid_slice {r : RingPanel M} {lo hi : ℕ} {t} (h : mid M t ∈ r.slice lo hi) : Side (r.sides lo hi) t := by
  obtain ⟨t', ⟨i, h1, h2, u, h3, h4⟩, h5⟩ := mem_iUnion₂.1 h
  obtain rfl := mid_range h5
  exact side_of (List.mem_map.2 ⟨u, List.mem_filterMap.2 ⟨i, List.mem_filter.2 ⟨List.mem_finRange i, by simp [h1, h2]⟩, h3⟩, rfl⟩) h4

theorem mid_cell {D : EmbeddedDisk M} {t} (h : mid M t ∈ D.cell) : ∃ u, (.inl u : TutteSide M) ∈ range D.dart ∧ triangleOf M t = triangleOf M u := by
  rcases h with (h | h) | ⟨-, h⟩
  · obtain ⟨t', ⟨a, -, u, hu, hut⟩, h5⟩ := mem_iUnion₂.1 h
    obtain rfl := mid_range h5
    exact ⟨u, ⟨a, hu⟩, hut.symm⟩
  · obtain ⟨a, h⟩ := mem_iUnion.1 h
    exact absurd h (mid_edge _)
  · exact absurd h (mid_corner _)

theorem mid_active {z : PeelState M} {t} : mid M t ∉ activeEdgeTrace z := by
  intro h
  obtain ⟨a, h⟩ := mem_iUnion.1 h
  obtain ⟨-, h⟩ := mem_iUnion.1 h
  exact mid_edge _ h
end disk

/-- The triangles of a cell are sides of the piece. -/
theorem mid_piece {x : PalmSample} {P : ℝ} {h : ℕ} {m : MosaicMarks} {p : MosaicPiece x} {j : ℕ} (hj : (finiteMosaicPieces x P h m)[j]? = some p) {t}
    (ht : mid (ST1.representative x.2.1.1.1) t ∈ p.cell) : Side (rawSides p) t := by
  cases hr : p.request with
  | fresh a => simp [MosaicPiece.cell, hr] at ht
  | central s u =>
    simp only [MosaicPiece.cell, hr] at ht
    obtain ⟨v, h1, h2⟩ := mid_slice ht
    exact ⟨v, (raw_central hr).mem_iff.2 h1, h2⟩
  | chunk a ε s u =>
    simp only [rawSides, MosaicPiece.sides, MosaicPiece.cell, hr] at ht ⊢; exact mid_slice ht
  | face a ε =>
    simp only [rawSides, MosaicPiece.sides, MosaicPiece.cell, hr] at ht ⊢; exact mid_slice ht
  | bridge a ε =>
    simp only [MosaicPiece.cell, hr] at ht
    cases hb : p.before with
    | none => simp [hb] at ht
    | some z => rw [hb] at ht; exact absurd ht mid_active
  | terminal a s =>
    have hr' := hr
    simp only [MosaicPiece.cell, hr] at ht
    cases hz : p.after with
    | none => simp [hz] at ht
    | some z =>
      rw [hz] at ht
      obtain ⟨u, h1, h2⟩ := mid_cell (show _ ∈ z.disk.cell from ht)
      obtain ⟨D, hD⟩ : ∃ D, p.terminalCell = some D := by unfold MosaicPiece.terminalCell; rw [hz]; exact ⟨_, rfl⟩
      have h3 : p.ownedDarts = range z.disk.dart := by unfold MosaicPiece.ownedDarts; rw [hr', hz]; rfl
      have h4 := (P1118.terminal_darts hj hr' hD).2
      refine side_of (u := u) ?_ h2
      simp only [rawSides, hr', hD, Option.map_some, Option.getD_some]
      exact mem_sides.2 (by rw [h4, h3]; exact h1)
  | sweep a s u =>
    simp only [MosaicPiece.cell, hr] at ht
    obtain ⟨i, ht⟩ := mem_iUnion.1 ht
    have hsides : rawSides p = p.sides := by simp [rawSides, hr]
    -- the sides of the step number i
    have sub : ∀ z, p.eventBefore i = some z → ∀ d, d ∈ P2046.stepSides (some z) (p.events.get i) (facePanel x.2.1) → d ∈ rawSides p := by
      intro z hz d hd
      rw [hsides]
      simp only [MosaicPiece.sides, hr]
      refine List.mem_flatMap.2 ⟨i, List.mem_finRange i, ?_⟩
      rw [hz]; exact hd
    have hg := P1118.piece_get hj
    rw [hr] at hg
    obtain ⟨z, H⟩ := step_of hg (List.getElem?_eq_getElem i.isLt)
    have hz := H.before
    rcases ht with ht | ht
    · obtain ⟨v, h1, h2⟩ := mid_cell ht
      exact side_of (sub z hz _ (List.mem_append_right _ (mem_sides.2 h1))) h2
    · rw [hz] at ht
      have ht : mid _ t ∈ exposedOperation x.2.1 z p.events[i] := ht
      unfold exposedOperation at ht
      cases hs : p.events[i].step with
      | bridge s' j' => rw [hs] at ht; exact absurd ht mid_active
      | face s' runs =>
        rw [hs] at ht
        rcases ht with ht | ht
        · obtain ⟨v, h1, h2⟩ := mid_slice ht
          refine ⟨v, sub z hz _ ?_, h2⟩
          unfold P2046.stepSides
          refine List.mem_append_left _ (List.mem_append_right _ ?_)
          have hs' : (p.events.get i).step = .face s' runs := hs
          simp only [hs']; exact h1
        · exact absurd ht mid_active

/-- **Near a set which the block covers every flag has a place in the raw block.** -/
theorem seen {S : Scene} (hF : S.Fit) {Z : Set ℂ} (hZ : S.Covers Z) {t} (ht : (S.tile t ∩ IGBlueprint.pt '' Z).Nonempty) : ∃ a, S.flag a = some t := by
  have hU : (⋃ p ∈ finiteMosaicPieces S.real.sample S.real.scale S.code.key.requests S.real.marks, p.cell) = univ := hF.2.1.2.2.2.1
  obtain ⟨p, hp, hc⟩ := mem_iUnion₂.1 (hU ▸ mem_univ (mid S.map t))
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hp
  obtain ⟨u, hu, h1⟩ := mid_piece hi hc
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hu
  -- the tile lies in the star of the piece
  have hstar : range (ST1.flagInclusion S.map.1.val t) ⊆ p.cell ∪ p.star := by
    have h2 : range (ST1.flagInclusion S.map.1.val u) ⊆ p.cell := side_cell hi hn
    rcases h1 with rfl | rfl
    · exact h2.trans subset_union_left
    · refine Subset.trans ?_ subset_union_right
      have h3 : ST1.flagInclusion S.map.1.val (seam S.map u) (ST1.triangleCorner 1) ∈ p.cell := by
        rw [seam_corner_one]; exact h2 ⟨_, rfl⟩
      exact subset_iUnion₂_of_subset _ ⟨1, h3⟩ subset_rfl
  have hmem : i ∈ S.code.groups.getD S.block.val [] := by
    refine hZ.2 i p hi ?_
    obtain ⟨y, hy, hy'⟩ := ht
    exact ⟨y, image_mono hstar hy, hy'⟩
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hmem
  have hpc : S.piece k = some p := (piece_of (S := S) hk).trans hi
  have hf : ∀ b, S.flag (k,n,b) = some (if b then seam S.map u else u) := fun b => by
    simp only [Scene.flag, hpc, Option.bind_some, hn, crossedFlag, Option.map_some]
  rcases h1 with rfl | rfl
  · exact ⟨_, hf false⟩
  · exact ⟨_, hf true⟩

end CriticalFK.P2045
#print axioms CriticalFK.P2045.seen
