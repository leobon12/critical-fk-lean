import CriticalFK.P1630Rows
import CriticalFK.P865Affine
import CriticalFK.P865Labels

/-! P1683: finitely many formulas. `Good n v f`: a formula of depth at most `n` with small constants has the value `v` and its
first part counts slots as `f`, on this sample. Sums of few good pairs are good; the coordinates of the requests are good. -/
noncomputable section
open Set CriticalFK.F07
open scoped Classical BigOperators
namespace CriticalFK.P1683
open I01 P875

/-- Formulas of depth at most `n`. -/
def box (d r : ℕ) : ℕ → Finset (S12.SlotExpression d r)
  | 0 => (Finset.univ.image .first ∪ Finset.univ.image .discrepancy) ∪ {.unit 0, .unit (-2)}
  | n + 1 => (box d r n ∪ (box d r n).image .neg) ∪ (box d r n ×ˢ box d r n).image fun p => .add p.1 p.2

theorem box_succ (d r n : ℕ) : box d r n ⊆ box d r (n + 1) := fun _ h =>
  Finset.mem_union_left _ (Finset.mem_union_left _ h)

theorem box_mono (d r : ℕ) {n k : ℕ} (h : n ≤ k) : box d r n ⊆ box d r k := by
  induction h with
  | refl => exact subset_rfl
  | step _ ih => exact ih.trans (box_succ _ _ _)

variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks}

def Good (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (n : ℕ) (v : ℤ) (f : Weight → ℤ) : Prop :=
  ∃ e ∈ box c.key.schema.first.length c.key.schema.chunks n,
    e.eval (chartCoordinates c.key x P m).Y (chartCoordinates c.key x P m).e = v ∧
    ∀ w ∈ P1630.even c x P m, e.compile.first (coordinateCount c x P m w) = f w

variable {n k : ℕ} {v v' : ℤ} {f f' : Weight → ℤ}

theorem Good.mono (h : Good c x P m n v f) (hk : n ≤ k) : Good c x P m k v f := by
  obtain ⟨e, h1, h2⟩ := h
  exact ⟨e, box_mono _ _ hk h1, h2⟩

theorem Good.congr (h : Good c x P m n v f) (hv : v' = v) (hf : ∀ w ∈ P1630.even c x P m, f' w = f w) :
    Good c x P m n v' f' := by
  obtain ⟨e, h1, h2, h3⟩ := h
  exact ⟨e, h1, h2.trans hv.symm, fun w hw => (h3 w hw).trans (hf w hw).symm⟩

theorem Good.add (h : Good c x P m n v f) (h' : Good c x P m n v' f') : Good c x P m (n + 1) (v + v') fun w => f w + f' w := by
  obtain ⟨e, h1, h2, h3⟩ := h
  obtain ⟨e', h1', h2', h3'⟩ := h'
  refine ⟨.add e e', Finset.mem_union_right _ (Finset.mem_image.2 ⟨(e, e'), Finset.mem_product.2 ⟨h1, h1'⟩, rfl⟩), ?_, fun w hw => ?_⟩
  · rw [← h2, ← h2']; rfl
  · change _ = f w + f' w
    rw [← h3 w hw, ← h3' w hw]; rfl

theorem Good.neg (h : Good c x P m n v f) : Good c x P m (n + 1) (-v) fun w => - f w := by
  obtain ⟨e, h1, h2, h3⟩ := h
  refine ⟨.neg e, Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ h1)), ?_, fun w hw => ?_⟩
  · rw [← h2]; rfl
  · change _ = - f w
    rw [← h3 w hw]; rfl

theorem good_zero (n : ℕ) : Good c x P m n 0 fun _ => 0 :=
  ⟨.unit 0, box_mono _ _ (Nat.zero_le n) (by simp [box]), rfl, fun _ _ => rfl⟩

theorem good_two (n : ℕ) : Good c x P m n (-2) fun _ => 0 :=
  ⟨.unit (-2), box_mono _ _ (Nat.zero_le n) (by simp [box]), rfl, fun _ _ => rfl⟩

theorem Good.sum {s : Finset ℕ} {v : ℕ → ℤ} {f : ℕ → Weight → ℤ} (h : ∀ i ∈ s, Good c x P m n (v i) (f i)) :
    Good c x P m (n + s.card) (∑ i ∈ s, v i) fun w => ∑ i ∈ s, f i w := by
  induction s using Finset.induction_on with
  | empty => simpa using good_zero _
  | insert a s ha ih =>
    have h1 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have h2 := (h a (Finset.mem_insert_self _ _)).mono (Nat.le_add_right n s.card)
    refine ((h2.add h1).mono (by rw [Finset.card_insert_of_notMem ha]; omega)).congr (Finset.sum_insert ha) fun w _ =>
      Finset.sum_insert ha

abbrev reqs (c : FiniteChartCode) : MosaicRequests := mosaicRequests c.key.requests

/-- A coordinate of a request. -/
theorem good_key {i r} (h : (reqs c)[i]? = some r) {k : S12.CoordinateKey}
    (hk : k ∈ requestCoordinates (reqs c) i r) (hn : ∀ b n, k ≠ .freshMark b n) :
    Good c x P m 0 (mosaicFirstValue x P c.key.requests m k) (keyCount c.key.requests x P m k) := by
  have hi := List.idxOf_lt_length_iff.mpr (P881.key_mem h hk hn)
  have he : c.key.schema.first[(⟨_, hi⟩ : Fin c.key.schema.first.length)] = k := List.getElem_idxOf hi
  refine ⟨.first ⟨_, hi⟩, by simp [box], ?_, fun w _ => ?_⟩
  · simp only [S12.SlotExpression.eval, chartCoordinates]
    rw [he]
    cases k <;> first | rfl | exact absurd rfl (hn _ _)
  · change keyCount c.key.requests x P m c.key.schema.first[(⟨_, hi⟩ : Fin c.key.schema.first.length)] w = _
    rw [he]

/-- The labels of one side of the slice number `i`. -/
def slots (x : PalmSample) (P : ℝ) (m : MosaicMarks) (q : MosaicRequests) (i : ℕ) (outer : Bool) (w : Weight) : ℤ :=
  ((P865.pieceAt x P m q i).map fun p => total (sliceLabels p outer) w).getD 0

theorem good_outer {i r} (h : (reqs c)[i]? = some r) (hr : r.isChunk = true) :
    Good c x P m 0 (P865.outerAt x P m (reqs c) i) (slots x P m (reqs c) i true) := by
  refine (good_key h (k := .outer (chunkRank (reqs c) i)) (by cases r <;> simp_all [MosaicRequest.isChunk, requestCoordinates])
    (by simp)).congr ?_ fun w _ => ?_
  · simp [mosaicFirstValue, P865.outer_value h hr, P865.outerAt, P865.pieceAt, h]
  · simp [keyCount, ringCount, P865.outer_value h hr, slots, P865.pieceAt, h]

theorem good_inner {i r} (h : (reqs c)[i]? = some r) (hr : r.isChunk = true) :
    Good c x P m 1 (P865.innerAt x P m (reqs c) i) (slots x P m (reqs c) i false) := by
  have hlt : chunkRank (reqs c) i < c.key.schema.chunks := by
    have := (List.getElem?_eq_some_iff.mp (P865.filter_get MosaicRequest.isChunk _ h hr)).1
    exact this
  have hd : Good c x P m 0 ((chartCoordinates c.key x P m).e ⟨_, hlt⟩) fun _ => 0 :=
    ⟨.discrepancy ⟨_, hlt⟩, by simp [box], rfl, fun _ _ => rfl⟩
  refine (hd.add (good_outer h hr)).congr ?_ fun w hw => ?_
  · change _ = (mosaicInner x P c.key.requests m ⟨_, hlt⟩ - mosaicOuter x P c.key.requests m ⟨_, hlt⟩) + _
    simp only [mosaicInner, mosaicOuter, P865.outer_value h hr, P865.innerAt, P865.outerAt, P865.pieceAt, h, Option.map_some,
      Option.getD_some]
    ring
  · have := hw.2 _ hlt
    simp only [ringCount, P865.outer_value h hr] at this
    simpa [slots, P865.pieceAt, h] using this

theorem good_sweep {i r} (h : (reqs c)[i]? = some r) (hr : r.isSweep = true) :
    Good c x P m 1 ((readMosaicPiece x P (reqs c) m i r).sideChange.1 + (readMosaicPiece x P (reqs c) m i r).sideChange.2)
      fun w => sideCount c.key.requests x P m .left (sweepRank (reqs c) i) w +
        sideCount c.key.requests x P m .right (sweepRank (reqs c) i) w := by
  refine Good.add ?_ ?_
  · refine (good_key h (k := .sweepLeft (sweepRank (reqs c) i)) (by cases r <;> simp_all [MosaicRequest.isSweep, requestCoordinates])
      (by simp)).congr ?_ fun w _ => rfl
    simp [mosaicFirstValue, P865.sweep_value h hr]
  · refine (good_key h (k := .sweepRight (sweepRank (reqs c) i)) (by cases r <;> simp_all [MosaicRequest.isSweep, requestCoordinates])
      (by simp)).congr ?_ fun w _ => rfl
    simp [mosaicFirstValue, P865.sweep_value h hr]

/-- A designated bridge: its number, and the slots of the disk cut off. -/
theorem good_bridge {i a ε e s j} (h : (reqs c)[i]? = some (.bridge a ε))
    (he : (readMosaicPiece x P (reqs c) m i (.bridge a ε)).events = [e]) (hs : e.step = .bridge s j) :
    Good c x P m 0 j fun w => total e.child.boundary w := by
  refine (good_key h (k := .bridge i) (by simp [requestCoordinates]) (by simp)).congr ?_ fun w _ => ?_
  · simp [mosaicFirstValue, P865.pieces_get, P865.pieceAt, h, he, hs]
  · simp [keyCount, bridgeCount, P865.pieces_get, P865.pieceAt, h, he, hs]

/-- A weight which is even vanishes at the active and target slots of measured states and at the slots glued by a designated jump. -/
theorem even_piece {w} (hw : w ∈ P1630.even c x P m) {i r} (h : (reqs c)[i]? = some r) {z}
    (hz : (readMosaicPiece x P (reqs c) m i r).before = some z ∨ (readMosaicPiece x P (reqs c) m i r).after = some z) :
    w z.frame.active = 0 ∧ w z.frame.target = 0 := by
  have hm : readMosaicPiece x P (reqs c) m i r ∈ finiteMosaicPieces x P c.key.requests m :=
    List.mem_of_getElem? (i := i) (by rw [P865.pieces_get, P865.pieceAt, h]; rfl)
  exact ⟨hw.1 _ (.inl (.inl (.inl ⟨_, hm, z, hz, .inl rfl⟩))), hw.1 _ (.inl (.inl (.inl ⟨_, hm, z, hz, .inr rfl⟩)))⟩

theorem even_glued {w} (hw : w ∈ P1630.even c x P m) {i r} (h : (reqs c)[i]? = some r) (hr : r.isJump = true) {z e}
    (hz : (readMosaicPiece x P (reqs c) m i r).before = some z) (he : e ∈ (readMosaicPiece x P (reqs c) m i r).events) {v : ℕ}
    (h1 : v ∈ z.disk.boundary ++ sliceLabels (readMosaicPiece x P (reqs c) m i r) true) (h2 : v ∉ e.after.disk.boundary)
    (h3 : v ∉ e.child.boundary) : w v = 0 := by
  have hm : readMosaicPiece x P (reqs c) m i r ∈ finiteMosaicPieces x P c.key.requests m :=
    List.mem_of_getElem? (i := i) (by rw [P865.pieces_get, P865.pieceAt, h]; rfl)
  exact hw.1 _ (.inl (.inl (.inr (.inl ⟨_, hm, by rw [P865.request_eq]; exact hr, z, hz, e, he, h1, h2, h3⟩))))

end CriticalFK.P1683
