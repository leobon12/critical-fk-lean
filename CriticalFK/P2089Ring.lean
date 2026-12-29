import CriticalFK.P1987Main
import CriticalFK.P1921Rings
import CriticalFK.P1986Defs

/-! P2089. The rings of a chart are drawn with the data of its own key. -/
noncomputable section
open Set
open scoped Classical BigOperators
namespace CriticalFK.P2089
open I01 P1893 P1987
open P1302 (callers)
open P1751 (requests)
open P1752 (pieceOf outerOf)
open P1598 (rq pc sl cR cI c_spec sl_request pc_request ringRuns slice_runs cut cut_length)
open P1921 (St Tiles)

variable {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x : PalmSample}

/-- Slices as numbers of requests. -/
def nums (J : Finset (Fin c.key.schema.chunks)) : Finset ℕ := J.image (cI c)

theorem cI_inj : Function.Injective (cI c) := fun i j h => Fin.ext ((c_spec i).2.2.1.symm.trans (h ▸ (c_spec j).2.2.1))

theorem piece_num {i r} (hi : (rq c)[i]? = some r) (hr : r.isChunk = true) : ∃ j : Fin c.key.schema.chunks, cI c j = i ∧ cR c j = r := by
  have hlt : chunkRank (rq c) i < c.key.schema.chunks :=
    (List.getElem?_eq_some_iff.mp (P865.filter_get MosaicRequest.isChunk _ hi hr)).1
  have h1 := P881.rank_inj _ _ (c_spec ⟨_, hlt⟩).1 (c_spec ⟨_, hlt⟩).2.1 hi hr (c_spec ⟨_, hlt⟩).2.2.1
  refine ⟨⟨_, hlt⟩, h1, ?_⟩
  have h2 := (c_spec ⟨_, hlt⟩).1
  rw [h1] at h2
  exact Option.some.inj (h2.symm.trans hi)

theorem outer_sl (j : Fin c.key.schema.chunks) : outerOf c (keyOf c P m x) (cI c j) = (sl c x P m j).outerStop - (sl c x P m j).outerStart := by
  have h := P1302.keyOuter_eq (c := c) (x := x) (P := P) (m := m) j (P1598.sl_get j)
  rw [← h]
  unfold outerOf P1302.keyOuter
  rw [(c_spec j).2.2.1]

/-- The widths of the slices before a cut of a tiled ring have the sum n. -/
theorem tiles_sum {J : Finset (Fin c.key.schema.chunks)} {r : List ℕ} (T : Tiles c x P m J r) {n : ℕ} (hn : n ≤ r.length)
    (hc : ∀ i ∈ J, (sl c x P m i).outerStop ≤ n ∨ n ≤ (sl c x P m i).outerStart) :
    ∑ i ∈ J.filter (fun i => (sl c x P m i).outerStop ≤ n), ((sl c x P m i).outerStop - (sl c x P m i).outerStart) = n := by
  have h1 : (Finset.range n) = (J.filter fun i => (sl c x P m i).outerStop ≤ n).biUnion fun i => Finset.Ico (sl c x P m i).outerStart (sl c x P m i).outerStop := by
    ext t
    simp only [Finset.mem_range, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Ico]
    constructor
    · intro ht
      obtain ⟨i, hi, h2, h3⟩ := T.cover t (by omega)
      exact ⟨i, ⟨hi, (hc i hi).resolve_right (by omega)⟩, h2, h3⟩
    · rintro ⟨i, ⟨-, h2⟩, h3, h4⟩; omega
  have h2 := congrArg Finset.card h1
  rw [Finset.card_range, Finset.card_biUnion] at h2
  · exact (Finset.sum_congr rfl fun i _ => (Nat.card_Ico _ _).symm).trans h2.symm
  · intro i hi j hj hij
    refine Finset.disjoint_left.2 ?_
    intro t h3 h4
    rw [Finset.mem_Ico] at h3 h4
    have := T.sep i (Finset.mem_filter.1 hi).1 j (Finset.mem_filter.1 hj).1 hij
    omega

/-- **A tiled ring is drawn.** -/
theorem ring_drawn (hs : c.Separable) (G : St c P m x) {J : Finset (Fin c.key.schema.chunks)} {r : List ℕ} (T : Tiles c x P m J r) :
    RingDrawn c P m x (keyOf c P m x) (nums J) r := by
  have hR := fun j => slice_runs G.real.1 j
  have hin : ∀ j ∈ J, (sl c x P m j).outerStop ≤ r.length := fun j hj => by have := (hR j).2.2; rwa [T.word j hj] at this
  have hcut : ∀ j ∈ J, cutOf c P m x (keyOf c P m x) (nums J) (cI c j) = (sl c x P m j).outerStart := by
    intro j hj
    have h1 := tiles_sum T (n := (sl c x P m j).outerStart) ((hR j).2.1.trans (hin j hj)) fun i hi => by
      by_cases hij : i = j
      · subst hij; exact .inr le_rfl
      · have := T.sep i hi j hj hij
        have := (hR j).2.1; have := (hR i).2.1
        omega
    rw [← h1]
    unfold cutOf nums
    rw [Finset.filter_image, Finset.sum_image fun i _ k _ h => cI_inj h]
    refine Finset.sum_congr (Finset.filter_congr fun i _ => ?_) fun i _ => outer_sl i
    constructor
    · rintro ⟨r1, r2, h2, h3, h4⟩
      cases (c_spec i).1.symm.trans h2
      cases (c_spec j).1.symm.trans h3
      exact h4
    · exact fun h => ⟨_, _, (c_spec i).1, (c_spec j).1, h⟩
  have hword : ∀ j ∈ J, (r.drop (cutOf c P m x (keyOf c P m x) (nums J) (cI c j))).take (outerOf c (keyOf c P m x) (cI c j)) = actualChunkRuns x P c.key.requests m j := by
    intro j hj
    rw [hcut j hj, outer_sl, (hR j).1, T.word j hj]; rfl
  refine ⟨?_, fun i hi => ?_, fun i hi b k hk => ?_⟩
  · have h1 := tiles_sum T le_rfl fun i hi => .inl (hin i hi)
    rw [Finset.filter_true_of_mem hin] at h1
    rw [← h1]
    unfold nums
    rw [Finset.sum_image fun i _ k _ h => cI_inj h]
    exact Finset.sum_congr rfl fun i _ => (outer_sl i).symm
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hi
    rw [hword j hj]
    have h1 := P1986.chunk_discrepancy G.real.1 j
    rw [P1598.sl_get, Option.map_some, Option.getD_some] at h1
    have h2 : discOf c (keyOf c P m x) (cI c j) = (chartCoordinates c.key x P m).e j := by
      unfold discOf
      have h3 : chunkRank (requests c) (cI c j) = j := (c_spec j).2.2.1
      rw [dite_eq_left (by rw [h3]; exact j.2), P1986.key_discrepancy hs G.real.1]
      exact congrArg _ (Fin.ext h3)
    rw [h2, ← h1, outer_sl]
    have h4 : (sl c x P m j).outerCount = (sl c x P m j).outerStop - (sl c x P m j).outerStart := rfl
    rw [h4]; ring
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hi
    rw [hword j hj]
    have h3 : chunkRank (requests c) (cI c j) = j := (c_spec j).2.2.1
    rw [h3] at hk
    change _ = actualChunkRuns x P c.key.requests m (compiledLayout c b).chunks[k].val
    rw [hk]

theorem mid_nums : midRing c = nums (P1598.ringCentral c) := by
  ext i
  simp only [midRing, nums, P1598.ringCentral, Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨-, t, u, h⟩
    obtain ⟨j, h1, h2⟩ := piece_num h rfl
    exact ⟨j, ⟨t, u, h2⟩, h1⟩
  · rintro ⟨j, ⟨t, u, h⟩, rfl⟩
    have h1 := (c_spec j).1
    rw [h] at h1
    exact ⟨(List.getElem?_eq_some_iff.1 h1).1, t, u, h1⟩

theorem at_nums (G : St c P m x) (a : S12.Address) (l : ℕ) : ringAt c P m x a l = nums (P1598.ringAt c x P m a l) := by
  ext i
  simp only [ringAt, nums, P1598.ringAt, Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨-, r, h1, h2, h3, h4⟩
    obtain ⟨j, h5, h6⟩ := piece_num h1 (P865.chunk_of_ring h2)
    have h7 := (P865.ring_jump h2).1
    refine ⟨j, ⟨by rw [h6]; exact h7, by rw [h6]; exact h3, ?_⟩, h5⟩
    have h8 := P1921.piece_desig G h1 h7
    rw [h3] at h8
    unfold sl
    rw [h5, h6]
    exact Option.some.inj (h8.symm.trans h4)
  · rintro ⟨j, ⟨h1, h2, h3⟩, rfl⟩
    have h4 := (c_spec j).1
    have hR : P865.isRing (cR c j) = true := by
      rcases P1597.ring_of_jump h1 with h | ⟨a, ε, h⟩
      · exact h
      · have := (c_spec j).2.1; rw [h] at this; cases this
    refine ⟨(List.getElem?_eq_some_iff.1 h4).1, _, h4, hR, h2, ?_⟩
    have h8 := P1921.piece_desig G h4 h1
    rw [h2] at h8
    exact h8.trans (congrArg some h3)

theorem mid_drawn (hs : c.Separable) (G : St c P m x) : RingDrawn c P m x (keyOf c P m x) (midRing c) (P1302.centralRuns x) :=
  mid_nums ▸ ring_drawn hs G G.central_tiles

/-- The ring at a jump. -/
theorem face_drawn (hs : c.Separable) (G : St c P m x) {j r} (hj : (requests c)[j]? = some r) (hr : P865.isRing r = true) :
    ∃ l e s runs, designatedStep x P (requests c) m r.address j = some l ∧ (mosaicTrace x r.address)[l]? = some e ∧ e.step = .face s runs ∧
      l = (pieceOf c x P m j r).first ∧ RingDrawn c P m x (keyOf c P m x) (ringAt c P m x r.address l) runs := by
  have h7 := (P865.ring_jump hr).1
  have h8 := P1921.piece_desig G hj h7
  obtain ⟨k, h5, h6⟩ := piece_num hj (P865.chunk_of_ring hr)
  have hk : k ∈ P1598.ringAt c x P m r.address (pieceOf c x P m j r).first :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [h6]; exact h7, by rw [h6], by unfold sl; rw [h5, h6]⟩
  obtain ⟨e, s, runs, h1, h2, T⟩ := G.face_tiles hk
  exact ⟨_, e, s, runs, h8, h1, h2, rfl, at_nums G _ _ ▸ ring_drawn hs G T⟩

end CriticalFK.P2089
