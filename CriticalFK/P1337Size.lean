import CriticalFK.P1337Env
import CriticalFK.P865Affine
import CriticalFK.P881Base

/-! P1337: every disk on which a request works has one source for all large sizes, and its perimeter is the size of this source. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical BigOperators
namespace CriticalFK.P1337
open I01 S08 P965 P1645 P872 P1514
open P865 (Adm adm_of outerAt innerAt firstAt pieceAt rings centrals isRing isBridge pieces_get firstAt_eq mem_rings mem_centrals)
open P881 (coordY coordE obsAt val disc ringOf outerTotal innerTotal SameRing terminalSize)
open P873 (IsCentral)

abbrev reqs (c : FiniteChartCode) : MosaicRequests := mosaicRequests c.key.requests

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {c : FiniteChartCode} {z : Ω × MosaicMarks}

theorem val_key {i r} (h : (reqs c)[i]? = some r) {k : S12.CoordinateKey} (hk : k ∈ requestCoordinates (reqs c) i r)
    (hn : ∀ b n, k ≠ .freshMark b n) (j : ℕ) : val c (coordY p c z j) k = mosaicFirstValue (p.finite j z.1) (p.scale j) c.key.requests z.2 k := by
  have hm := P881.key_mem h hk hn
  have hi := List.idxOf_lt_length_iff.mpr hm
  have he : c.key.schema.first[(⟨_, hi⟩ : Fin c.key.schema.first.length)] = k := List.getElem_idxOf hi
  unfold P881.val
  rw [dite_eq_left hm]
  simp only [coordY, chartCoordinates]
  split
  · next b n h1 => exact absurd (he.symm.trans h1) (hn b n)
  · rw [he]

theorem val_outer {i r} (h : (reqs c)[i]? = some r) (hr : r.isChunk = true) (j : ℕ) :
    val c (coordY p c z j) (.outer (chunkRank (reqs c) i)) = outerAt (p.finite j z.1) (p.scale j) z.2 (reqs c) i := by
  rw [val_key h (by cases r <;> simp_all [MosaicRequest.isChunk, requestCoordinates]) (by simp)]
  simp [mosaicFirstValue, P865.outer_value h hr, outerAt, pieceAt, h]

theorem disc_key {i r} (h : (reqs c)[i]? = some r) (hr : r.isChunk = true) (j : ℕ) :
    disc c (coordE p c z j) (chunkRank (reqs c) i) =
      innerAt (p.finite j z.1) (p.scale j) z.2 (reqs c) i - outerAt (p.finite j z.1) (p.scale j) z.2 (reqs c) i := by
  have hlt : chunkRank (reqs c) i < c.key.schema.chunks := (List.getElem?_eq_some_iff.mp (P865.filter_get MosaicRequest.isChunk _ h hr)).1
  unfold P881.disc
  rw [dite_eq_left hlt]
  change mosaicInner _ _ c.key.requests _ ⟨_, hlt⟩ - mosaicOuter _ _ c.key.requests _ ⟨_, hlt⟩ = _
  simp only [mosaicInner, mosaicOuter, P865.outer_value h hr, innerAt, outerAt, pieceAt, h, Option.map_some, Option.getD_some]

theorem totals (i j : ℕ) :
    outerTotal c (ringOf p c z) (coordY p c z j) i = ∑ i' ∈ ringOf p c z i, outerAt (p.finite j z.1) (p.scale j) z.2 (reqs c) i' ∧
    innerTotal c (ringOf p c z) (coordY p c z j) (coordE p c z j) i =
      ∑ i' ∈ ringOf p c z i, innerAt (p.finite j z.1) (p.scale j) z.2 (reqs c) i' := by
  constructor <;> refine Finset.sum_congr rfl fun i' hi' => ?_ <;> obtain ⟨r, h, hr⟩ := P881.ring_chunk hi'
  · exact val_outer h hr j
  · rw [val_outer h hr, disc_key h hr]; ring

theorem step_eq (i j : ℕ) : obsAt p z (P881.stepNumber c i) j = firstAt (p.finite j z.1) (p.scale j) z.2 (reqs c) i := by
  simp only [obsAt, P881.stepNumber, pieces_get, firstAt]
  cases pieceAt (p.finite j z.1) (p.scale j) z.2 (mosaicRequests c.key.requests) i <;> simp

theorem central_iff {r : MosaicRequest} : P881.isCentral r = true ↔ IsCentral r := by
  cases r <;> simp [P881.isCentral, IsCentral]

theorem ring_iff {r : MosaicRequest} : isRing r = true ↔ r.isChunk = true ∧ P881.isCentral r = false := by
  cases r <;> simp [P881.isCentral, isRing, MosaicRequest.isChunk]

theorem ring_central {i : ℕ} (hi : i ∈ centrals (reqs c)) : ringOf p c z i = centrals (reqs c) := by
  obtain ⟨t, u, h⟩ := mem_centrals.1 hi
  ext i'
  refine ⟨fun h' => ?_, fun h' => ?_⟩
  · obtain ⟨-, r, r', h1, h2, -, -, h3, -⟩ := Finset.mem_filter.1 h'
    cases h.symm.trans h1
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (List.getElem?_eq_some_iff.mp h2).1, r', h2, central_iff.1 (h3 ▸ rfl)⟩
  · obtain ⟨t', u', h2⟩ := mem_centrals.1 h'
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (List.getElem?_eq_some_iff.mp h2).1, _, _, h, h2, rfl, rfl, rfl, fun h => by cases h⟩

/-- The slices of the ring of a jump, from some size on. -/
theorem ring_ev (E : Env p z.1 c.key.requests z.2) {i r} (h : (reqs c)[i]? = some r) (hr : isRing r = true) :
    ∀ᶠ j in atTop, ringOf p c z i = (rings (reqs c) r.address).filter fun i' =>
      firstAt (p.finite j z.1) (p.scale j) z.2 (reqs c) i' = firstAt (p.finite j z.1) (p.scale j) z.2 (reqs c) i := by
  have works : ∀ {i' r'}, (reqs c)[i']? = some r' → isRing r' = true → r'.address = r.address → IsLab (reqs c) r.address (.first i') :=
    fun h1 h2 h3 => ⟨_, h1, h3, .inr (.inl (P865.ring_jump h2).1)⟩
  have hn : Named (reqs c) r.address := named_of_occurs (occurs_of h (P865.ring_jump hr).2)
  have key : ∀ᶠ j in atTop, ∀ i' ∈ Finset.range (reqs c).length, (i' ∈ ringOf p c z i ↔ i' ∈ (rings (reqs c) r.address).filter fun i' =>
      firstAt (p.finite j z.1) (p.scale j) z.2 (reqs c) i' = firstAt (p.finite j z.1) (p.scale j) z.2 (reqs c) i) := by
    refine (Finset.eventually_all _).2 fun i' hi' => ?_
    by_cases h1 : i' ∈ rings (reqs c) r.address
    swap
    · refine .of_forall fun j => iff_of_false (fun h2 => h1 ?_) fun h2 => h1 (Finset.mem_filter.1 h2).1
      obtain ⟨-, s, s', k1, k2, k3, k4, k5, k6⟩ := Finset.mem_filter.1 h2
      cases h.symm.trans k1
      have k7 := (ring_iff.1 hr).2
      exact mem_rings.2 ⟨s', k2, ring_iff.2 ⟨k4, k5 ▸ k7⟩, (k6 k7).1.symm⟩
    obtain ⟨r', h2, h3, h4⟩ := mem_rings.1 h1
    have mem : (∀ᶠ j in atTop, firstAt (p.finite j z.1) (p.scale j) z.2 (reqs c) i' = firstAt (p.finite j z.1) (p.scale j) z.2 (reqs c) i) →
        i' ∈ ringOf p c z i := fun h5 => by
      refine Finset.mem_filter.2 ⟨hi', r, r', h, h2, (ring_iff.1 hr).1, (ring_iff.1 h3).1, (ring_iff.1 hr).2.trans (ring_iff.1 h3).2.symm,
        fun _ => ⟨h4.symm, h5.mono fun j hj => ?_⟩⟩
      rw [step_eq, step_eq, hj]
    have eq : i' ∈ ringOf p c z i → ∀ᶠ j in atTop, firstAt (p.finite j z.1) (p.scale j) z.2 (reqs c) i' =
        firstAt (p.finite j z.1) (p.scale j) z.2 (reqs c) i := fun h5 => by
      obtain ⟨-, s, s', k1, k2, k3, k4, k5, k6⟩ := Finset.mem_filter.1 h5
      cases h.symm.trans k1
      refine (k6 (ring_iff.1 hr).2).2.mono fun j hj => ?_
      rw [step_eq, step_eq] at hj
      exact_mod_cast hj.symm
    have ne : (∀ᶠ j in atTop, firstAt (p.finite j z.1) (p.scale j) z.2 (reqs c) i' ≠ firstAt (p.finite j z.1) (p.scale j) z.2 (reqs c) i) →
        ∀ᶠ j in atTop, (i' ∈ ringOf p c z i ↔ i' ∈ (rings (reqs c) r.address).filter fun i' =>
          firstAt (p.finite j z.1) (p.scale j) z.2 (reqs c) i' = firstAt (p.finite j z.1) (p.scale j) z.2 (reqs c) i) := fun h5 => by
      refine h5.mono fun j hj => iff_of_false (fun h6 => ?_) fun h6 => hj (Finset.mem_filter.1 h6).2
      obtain ⟨j', a, b⟩ := ((eq h6).and h5).exists
      exact b a
    rcases P1647.order E.typ hn (works h2 h3 h4) (works h hr rfl) with k | k | k
    · exact ne (k.mono fun j hj => (show _ < _ from hj).ne)
    · exact k.mono fun j hj => iff_of_true (mem k) (Finset.mem_filter.2 ⟨h1, hj⟩)
    · exact ne (k.mono fun j hj => (show _ < _ from hj).ne')
  refine key.mono fun j hj => Finset.ext fun i' => ?_
  by_cases h1 : i' ∈ Finset.range (reqs c).length
  · exact hj i' h1
  · exact iff_of_false (fun h2 => h1 (Finset.mem_filter.1 h2).1) fun h2 => h1 (Finset.mem_filter.1 (Finset.mem_filter.1 h2).1).1

/-- The number of a bridge request is the perimeter of its child. -/
theorem val_bridge {i r} (h : (reqs c)[i]? = some r) (hb : isBridge r = true) {j : ℕ} (A : Adm (p.finite j z.1) (p.scale j) (reqs c) z.2) {e s k}
    (he : (mosaicTrace (p.finite j z.1) r.address)[firstAt (p.finite j z.1) (p.scale j) z.2 (reqs c) i]? = some e) (hs : e.step = .bridge s k) :
    val c (coordY p c z j) (.bridge i) = k := by
  cases r <;> simp only [isBridge, Bool.false_eq_true] at hb
  rename_i a ε
  rw [val_key h (by simp [requestCoordinates]) (by simp)]
  obtain ⟨e', s', k', h1, h2, -, h3⟩ := P865.bridge_kind (A.valid i _ h)
  rw [firstAt_eq h] at he
  obtain rfl := Option.some.inj (he.symm.trans h3)
  exact P865.cutAt_eq h h1 hs

/-- **One source** for the disk of a caller on which a request works. -/
theorem source_ev (E : Env p z.1 c.key.requests z.2) {i0 : ℕ} {r0 : MosaicRequest} (h0 : (reqs c)[i0]? = some r0) (hc : ¬ IsCentral r0)
    (hf : ∀ a, r0 ≠ .fresh a) : ∃ k : P881.Source, k.Valid c ∧
      ∀ᶠ j in atTop, rimLen (p.finite j z.1) r0.address = k.size c (ringOf p c z) (coordY p c z j) (coordE p c z j) := by
  have hA : ∀ᶠ j in atTop, Adm (p.finite j z.1) (p.scale j) (reqs c) z.2 := E.adm.mono fun j hj => adm_of hj
  have hl := alive_ev E h0 hc
  have root : r0.address = [] ∨ r0.address = [0] → ∃ i1 ∈ centrals (reqs c), ∀ᶠ j in atTop, ∃ pair, embeddedCut (markedLoop (p.finite j z.1)) = some pair ∧
      ((pair.1.filling.1 : ℤ) = outerTotal c (ringOf p c z) (coordY p c z j) i1) ∧
      ((pair.2.filling.1 : ℤ) = innerTotal c (ringOf p c z) (coordY p c z j) (coordE p c z j) i1) := fun _ => by
    have cut : ∀ᶠ j in atTop, Adm (p.finite j z.1) (p.scale j) (reqs c) z.2 ∧ ∃ pair, embeddedCut (markedLoop (p.finite j z.1)) = some pair := by
      filter_upwards [hA, hl] with j A ⟨d, u, hd, _⟩
      exact ⟨A, P865.cut_of hd⟩
    obtain ⟨j, A, pair, hp⟩ := cut.exists
    obtain ⟨i1, hi1, -⟩ := P865.central_full A hp ⟨0, (P865.central_panel hp).1⟩
    refine ⟨i1, hi1, cut.mono fun j ⟨A, pair, hp⟩ => ⟨pair, hp, ?_, ?_⟩⟩
    · rw [(totals i1 j).1, ring_central hi1, (P865.central_lengths A hp).1]; exact_mod_cast (P874.central_split _ hp).2.1
    · rw [(totals i1 j).2, ring_central hi1, (P865.central_lengths A hp).2]; exact_mod_cast (P874.central_split _ hp).2.2.1
  rcases P1311.address_cases r0.address with ha | ha | ⟨n, s, ha⟩
  · obtain ⟨i1, h1, h2⟩ := root (.inl ha)
    obtain ⟨t, u, h1⟩ := mem_centrals.1 h1
    refine ⟨.outer i1, ⟨_, h1, rfl⟩, h2.mono fun j ⟨pair, hp, h3, _⟩ => ?_⟩
    rw [ha]
    exact Eq.trans (by simp [rimLen, P656.boundary_length, mosaicCaller, hp, freshCaller]) h3
  · obtain ⟨i1, h1, h2⟩ := root (.inr ha)
    obtain ⟨t, u, h1⟩ := mem_centrals.1 h1
    refine ⟨.inner i1, ⟨_, h1, rfl⟩, h2.mono fun j ⟨pair, hp, _, h3⟩ => ?_⟩
    rw [ha]
    exact Eq.trans (by simp [rimLen, P656.boundary_length, mosaicCaller, hp, freshCaller, descendMosaicCaller]) h3
  · obtain ⟨i, r, hi, hr, hj, hcut⟩ := cut_ev E h0 hc hf ha
    subst hr
    cases hb : isRing r with
    | true =>
      refine ⟨.inner i, ⟨r, hi, (ring_iff.1 hb).1⟩, ?_⟩
      filter_upwards [hA, hcut, ring_ev E hi hb] with j A ⟨d, w, e, hd, hw, he, hd'⟩ h1
      rcases P865.jump_kind A hi hj rfl he with ⟨-, -, h2⟩ | ⟨⟨σ, runs, h2⟩, -, -⟩
      · rw [hb] at h2; cases h2
      rw [ha, rimLen_eq hd', P505.detachedCaller_disk, ← (P865.child_size he).2 _ _ h2]
      exact ((totals i j).2.trans (by rw [h1, (P865.ring_lengths A (mem_rings.2 ⟨r, hi, hb, rfl⟩) he h2).2])).symm
    | false =>
      have hb' : isBridge r = true := by cases r <;> simp_all [isRing, isBridge, MosaicRequest.isJump]
      refine ⟨.bridge i, ?_, ?_⟩
      · cases r <;> simp only [isBridge, Bool.false_eq_true] at hb'
        exact ⟨_, _, hi⟩
      filter_upwards [hA, hcut] with j A ⟨d, w, e, hd, hw, he, hd'⟩
      rcases P865.jump_kind A hi hj rfl he with ⟨⟨σ, k, h2⟩, -⟩ | ⟨-, -, h2⟩
      · rw [ha, rimLen_eq hd', P505.detachedCaller_disk, ← (P865.child_size he).1 _ _ h2]
        exact (val_bridge hi hb' A he h2).symm
      · rw [hb] at h2; cases h2

/-- The size of a terminal which does not explore. -/
theorem terminal_rim {i a} (h : (reqs c)[i]? = some (.terminal a .start)) {j : ℕ} {d} (hd : mosaicCaller (p.finite j z.1) a = some d) :
    obsAt p z (terminalSize c i) j = rimLen (p.finite j z.1) a := by
  have size : ∀ {N : ℕ+} {M : ST1.Decorated N} (D : EmbeddedDisk M) (k : ℕ), (D.rerootAt k).filling.1 = D.filling.1 := by
    intro N M D k; unfold EmbeddedDisk.rerootAt; split <;> rfl
  rw [rimLen_eq hd]
  simp only [obsAt, terminalSize, slotRowValue, pieces_get, pieceAt, h, Option.map_some, Option.bind_some, MosaicPiece.terminalDisk, MosaicPiece.terminalCell,
    readMosaicPiece, MosaicRequest.address, requestStep, first_state hd]
  split <;> simp [PeelState.pointedDisk, size]

end CriticalFK.P1337
#print axioms CriticalFK.P1337.source_ev
#print axioms CriticalFK.P1337.terminal_rim
