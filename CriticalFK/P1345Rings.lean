import CriticalFK.P1345Tile
import CriticalFK.P1648Source

/-! P1345: the values of the cuts of a ring at the formal point: every cut has an outer number between 0 and 2 and an inner number between 0 and 3,
because it is a partial sum of the numbers of the slices, and these are nonnegative with sum 2 (outer) and 2 or 3 (inner). -/
noncomputable section
open Set MeasureTheory Filter Topology CriticalFK.F07
open scoped Classical BigOperators
namespace CriticalFK.P1345
open I01 S08 P881 P965 P1645 P1647 P1514
open P865 (isRing rings centrals mem_rings mem_centrals firstAt firstAt_eq outerAt innerAt adm_of pieceAt)
open P873 (IsCentral)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {c : FiniteChartCode} {z : Ω × MosaicMarks}
  {δ : IntVec c.key.schema.chunks} {y : IntVec c.key.schema.first.length}

theorem filter_rank {α : Type} (f : α → Bool) : ∀ (l : List α) {i : ℕ} {r : α}, l[i]? = some r → f r = true → (l.filter f)[((l.take i).filter f).length]? = some r := by
  intro l
  induction l with
  | nil => intro i r h; simp at h
  | cons a l ih =>
    intro i r h hr
    cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; simp [hr]
    | succ i =>
      have := ih (i := i) (r := r) (by simpa using h) hr
      by_cases ha : f a = true
      · simpa [ha] using this
      · simpa [ha] using this

/-- The slice number of a request. -/
theorem piece_rank (x : PalmSample) (P : ℝ) (m : MosaicMarks) {h i : ℕ} {r} (hi : (mosaicRequests h)[i]? = some r) (hr : r.isChunk = true) :
    pieceWithChunk (finiteMosaicPieces x P h m) (chunkRank (mosaicRequests h) i) = some (readMosaicPiece x P (mosaicRequests h) m i r) := by
  have h1 := filter_rank (fun a : MosaicPiece x => a.request.isChunk) (finiteMosaicPieces x P h m) (P1179.pieces_get hi) (by rw [P865.request_eq]; exact hr)
  unfold pieceWithChunk
  rw [← h1]
  congr 1
  unfold chunkRank
  have h2 : ((finiteMosaicPieces x P h m).map (·.request)) = mosaicRequests h := by
    refine List.ext_getElem? fun k => ?_
    rw [List.getElem?_map]
    cases hk : (mosaicRequests h)[k]? with
    | none =>
      have : (finiteMosaicPieces x P h m)[k]? = none := by
        rw [List.getElem?_eq_none_iff] at hk ⊢
        simpa [finiteMosaicPieces] using hk
      rw [this]; rfl
    | some r => rw [P1179.pieces_get hk]; simp [P865.request_eq]
  conv_lhs => rw [← h2]
  rw [← List.map_take, List.filter_map, List.length_map]
  rfl

theorem outer_coord (j : ℕ) {i : ℕ} {r} (hi : (reqs c)[i]? = some r) (hr : r.isChunk = true) :
    val c (coordY p c z j) (.outer (chunkRank (reqs c) i)) = outerAt (p.finite j z.1) (p.scale j) z.2 (reqs c) i := by
  have hm : S12.CoordinateKey.outer (chunkRank (reqs c) i) ∈ c.key.schema.first :=
    key_mem hi (by cases r <;> first | exact List.mem_singleton_self _ | cases hr) (by simp)
  have hl := List.idxOf_lt_length_iff.mpr hm
  have he : c.key.schema.first[(⟨_, hl⟩ : Fin c.key.schema.first.length)] = .outer (chunkRank (reqs c) i) := List.getElem_idxOf hl
  rw [P881.val, dite_eq_left hm]
  simp only [coordY, chartCoordinates, he, mosaicFirstValue]
  rw [piece_rank _ _ _ hi hr]
  simp [outerAt, pieceAt, hi]

theorem inner_coord (j : ℕ) {i : ℕ} {r} (hi : (reqs c)[i]? = some r) (hr : r.isChunk = true) :
    val c (coordY p c z j) (.outer (chunkRank (reqs c) i)) + disc c (coordE p c z j) (chunkRank (reqs c) i) =
      innerAt (p.finite j z.1) (p.scale j) z.2 (reqs c) i := by
  have hlt : chunkRank (reqs c) i < c.key.schema.chunks := by
    change chunkRank (reqs c) i < (mosaicSchema (mosaicRequests c.key.requests)).chunks
    have h1 := (List.getElem?_eq_some_iff.1 (filter_rank MosaicRequest.isChunk (reqs c) hi hr)).1
    simpa [mosaicSchema, chunkRank] using h1
  rw [outer_coord j hi hr, disc, dite_eq_left hlt]
  simp only [coordE, chartCoordinates, mosaicCoordinates, mosaicInner, mosaicOuter]
  rw [piece_rank _ _ _ hi hr]
  simp [outerAt, innerAt, pieceAt, hi]

section sums
variable {R : Finset ℕ}

theorem outer_nonneg (H : NormalOn p c z δ y) (k : ℕ) : 0 ≤ val c y (.outer k) := by
  unfold P881.val
  split_ifs with h
  · exact (H.outer _ k (List.getElem_idxOf (List.idxOf_lt_length_iff.mpr h))).1
  · exact le_rfl

theorem disc_nonneg (hδ : UnitPoint c δ) (k : ℕ) : 0 ≤ disc c δ k := by
  unfold disc
  split_ifs with h
  · rcases hδ with rfl | ⟨a, rfl⟩
    · exact le_rfl
    · by_cases h1 : (⟨k, h⟩ : Fin c.key.schema.chunks) = a
      · subst h1; simp
      · rw [Pi.single_eq_of_ne h1]
  · exact le_rfl

/-- Partial sums of the outer and of the inner numbers. -/
theorem sums_val (H : NormalOn p c z δ y) (hδ : UnitPoint c δ) {i0 : ℕ} {r0} (h0 : (reqs c)[i0]? = some r0) (hr0 : r0.isChunk = true)
    {A : Finset ℕ} (hA : A ⊆ ringOf p c z i0) :
    (∃ v : ℤ, 0 ≤ v ∧ v ≤ 2 ∧ VOn p c z δ y (fun j => ∑ i ∈ A, outerAt (p.finite j z.1) (p.scale j) z.2 (reqs c) i) v) ∧
    ∃ v : ℤ, 0 ≤ v ∧ v ≤ 3 ∧ VOn p c z δ y (fun j => ∑ i ∈ A, innerAt (p.finite j z.1) (p.scale j) z.2 (reqs c) i) v := by
  constructor
  · refine ⟨∑ i ∈ A, val c y (.outer (chunkRank (reqs c) i)), Finset.sum_nonneg fun i _ => outer_nonneg H _, ?_,
      (VOn.aff (Aff.sum A fun i => Aff.val (.outer (chunkRank (reqs c) i))) (.of_forall fun j => ?_))⟩
    · rw [← H.ring i0 r0 h0 hr0]
      exact Finset.sum_le_sum_of_subset_of_nonneg hA fun i _ _ => outer_nonneg H _
    · refine Finset.sum_congr rfl fun i hi => ?_
      obtain ⟨r, h1, h2⟩ := ring_chunk (hA hi)
      exact (outer_coord j h1 h2).symm
  · refine ⟨∑ i ∈ A, (val c y (.outer (chunkRank (reqs c) i)) + disc c δ (chunkRank (reqs c) i)),
      Finset.sum_nonneg fun i _ => add_nonneg (outer_nonneg H _) (disc_nonneg hδ _), ?_,
      (VOn.aff (Aff.sum A fun i => (Aff.val (.outer (chunkRank (reqs c) i))).add (Aff.disc (chunkRank (reqs c) i))) (.of_forall fun j => ?_))⟩
    · have h1 : innerTotal c (ringOf p c z) y δ i0 ≤ 3 := by rcases H.inner i0 r0 h0 hr0 with h | h <;> omega
      exact (Finset.sum_le_sum_of_subset_of_nonneg hA fun i _ _ => add_nonneg (outer_nonneg H _) (disc_nonneg hδ _)).trans h1
    · refine Finset.sum_congr rfl fun i hi => ?_
      obtain ⟨r, h1, h2⟩ := ring_chunk (hA hi)
      exact (inner_coord j h1 h2).symm
end sums

theorem central_set {i0 : ℕ} {a b} (h0 : (reqs c)[i0]? = some (.central a b)) : ringOf p c z i0 = centrals (reqs c) := by
  ext i
  constructor
  · intro h
    obtain ⟨-, r, r', h1, h2, h3, h4, h5, -⟩ := Finset.mem_filter.1 h
    cases h0.symm.trans h1
    cases r' <;> simp only [isCentral, Bool.true_eq_false] at h5
    exact mem_centrals.2 ⟨_, _, h2⟩
  · intro h
    obtain ⟨t, u, h1⟩ := mem_centrals.1 h
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (List.getElem?_eq_some_iff.1 h1).1, _, _, h0, h1, rfl, rfl, rfl, fun h => by cases h⟩

theorem step_first (j : ℕ) {i : ℕ} {r} (hi : (reqs c)[i]? = some r) :
    obsAt p z (stepNumber c i) j = firstAt (p.finite j z.1) (p.scale j) z.2 (reqs c) i := by
  unfold obsAt stepNumber
  rw [P1179.pieces_get hi, firstAt_eq hi]; rfl

/-- **The slices of a ring do not change** with the sample. -/
theorem ring_set (H : Ctx p c z δ y) {i0 : ℕ} {r0} (h0 : (reqs c)[i0]? = some r0) (hr0 : isRing r0 = true) :
    ∀ᶠ j in atTop, ringOf p c z i0 = mates (p.finite j z.1) (p.scale j) z.2 (reqs c) r0.address i0 := by
  have E := H.env
  have hn := P1648.jump_named E h0 (P865.ring_jump hr0).1
  have kind : ∀ {r : MosaicRequest}, isRing r = true → r.isChunk = true ∧ isCentral r = false := by
    intro r h; cases r <;> simp only [isRing, Bool.false_eq_true] at h <;> exact ⟨rfl, rfl⟩
  have key : ∀ i ∈ Finset.range (reqs c).length, ∀ᶠ j in atTop, i ∈ ringOf p c z i0 ↔ i ∈ mates (p.finite j z.1) (p.scale j) z.2 (reqs c) r0.address i0 := by
    intro i hi
    have hri := List.getElem?_eq_getElem (Finset.mem_range.1 hi)
    set r := (reqs c)[i]'(Finset.mem_range.1 hi) with hrdef
    by_cases hr : isRing r = true ∧ r.address = r0.address
    · obtain ⟨hr, ha⟩ := hr
      have w0 : IsLab (mosaicRequests c.key.requests) r0.address (.first i0) := ⟨r0, h0, rfl, .inr (.inl (P865.ring_jump hr0).1)⟩
      have w1 : IsLab (mosaicRequests c.key.requests) r0.address (.first i) := ⟨r, hri, ha, .inr (.inl (P865.ring_jump hr).1)⟩
      have e : ∀ {i r} (h : (reqs c)[i]? = some r) j, vl p z.1 c.key.requests z.2 r0.address (.first i) j = firstAt (p.finite j z.1) (p.scale j) z.2 (reqs c) i := by
        intro i r h j; rfl
      have h1 : ∀ j, i ∈ mates (p.finite j z.1) (p.scale j) z.2 (reqs c) r0.address i0 ↔
          firstAt (p.finite j z.1) (p.scale j) z.2 (reqs c) i = firstAt (p.finite j z.1) (p.scale j) z.2 (reqs c) i0 := fun j =>
        ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2 ⟨mem_rings.2 ⟨r, hri, hr, ha⟩, h⟩⟩
      have h2 : i ∈ ringOf p c z i0 ↔ ∀ᶠ j in atTop, firstAt (p.finite j z.1) (p.scale j) z.2 (reqs c) i0 = firstAt (p.finite j z.1) (p.scale j) z.2 (reqs c) i := by
        constructor
        · intro h
          obtain ⟨-, s, s', k1, k2, -, -, -, k3⟩ := Finset.mem_filter.1 h
          cases h0.symm.trans k1
          cases hri.symm.trans k2
          filter_upwards [(k3 (kind hr0).2).2] with j hj
          rw [step_first j h0, step_first j hri] at hj
          exact_mod_cast hj
        · intro h
          refine Finset.mem_filter.2 ⟨hi, r0, r, h0, hri, (kind hr0).1, (kind hr).1, (kind hr0).2.trans (kind hr).2.symm, fun _ => ⟨ha.symm, ?_⟩⟩
          filter_upwards [h] with j hj
          rw [step_first j h0, step_first j hri, hj]
      rcases order (typ_of E.set) hn w0 w1 with k | k | k
      · have : i ∉ ringOf p c z i0 := fun h => by obtain ⟨j, a, b⟩ := (k.and (h2.1 h)).exists; rw [e h0, e hri] at a; omega
        filter_upwards [k] with j hj
        rw [h1]; rw [e h0, e hri] at hj; exact ⟨fun h => (this h).elim, fun h => by omega⟩
      · have : i ∈ ringOf p c z i0 := h2.2 (k.mono fun j hj => by rw [e h0, e hri] at hj; exact hj)
        filter_upwards [k] with j hj
        rw [h1]; rw [e h0, e hri] at hj; exact ⟨fun _ => hj.symm, fun _ => this⟩
      · have : i ∉ ringOf p c z i0 := fun h => by obtain ⟨j, a, b⟩ := (k.and (h2.1 h)).exists; rw [e h0, e hri] at a; omega
        filter_upwards [k] with j hj
        rw [h1]; rw [e h0, e hri] at hj; exact ⟨fun h => (this h).elim, fun h => by omega⟩
    · refine .of_forall fun j => ⟨fun h => (hr ?_).elim, fun h => (hr ?_).elim⟩
      · obtain ⟨-, s, s', k1, k2, -, k4, k5, k3⟩ := Finset.mem_filter.1 h
        cases h0.symm.trans k1
        cases hri.symm.trans k2
        refine ⟨?_, (k3 (kind hr0).2).1.symm⟩
        rw [(kind hr0).2] at k5
        generalize r = s at k4 k5
        cases s <;> first | rfl | exact absurd k4 (by decide) | exact absurd k5 (by decide) | (simp [MosaicRequest.isChunk, isCentral] at k4 k5)
      · obtain ⟨s, k1, k2, k3⟩ := mem_rings.1 (Finset.mem_filter.1 h).1
        cases hri.symm.trans k1
        exact ⟨k2, k3⟩
  filter_upwards [(Filter.eventually_all_finset _).2 key] with j hj
  ext i
  by_cases hi : i ∈ Finset.range (reqs c).length
  · exact hj i hi
  · refine ⟨fun h => (hi (Finset.mem_filter.1 h).1).elim, fun h => ?_⟩
    exact (hi (Finset.mem_filter.1 (Finset.mem_filter.1 h).1).1).elim

end CriticalFK.P1345
