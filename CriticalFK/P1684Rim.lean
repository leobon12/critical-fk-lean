import CriticalFK.P1684Step
import CriticalFK.P964Pool
import CriticalFK.P1648New

/-! P1684: the rim of a disk at its birth: its length, its source, and the passage to the first state. -/
noncomputable section
open Set
open scoped Classical BigOperators
namespace CriticalFK.P1684
open I01 S03 P872 P873 P875 P1514 P1683
open P865 hiding reqs

variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks} {n : S12.Address}

/-- The disk of `n` contains a working piece: a request of `n` or of a caller below. -/
def Busy (c : FiniteChartCode) (n : S12.Address) : Prop :=
  ∃ (j : ℕ) (r : MosaicRequest), (reqs c)[j]? = some r ∧ ¬ IsCentral r ∧ (∀ a, r ≠ .fresh a) ∧ Under n r.address

theorem Busy.occurs (h : Busy c n) : Occurs (reqs c) n := by
  obtain ⟨j, r, hj, h1, -, h3⟩ := h
  exact (occurs_of hj h1).up h3

theorem Busy.birth (N : Nice c x P m) {s} (h : Busy c (child n s)) : ∃ k r, (reqs c)[k]? = some r ∧ r.address = n ∧ r.isJump = true ∧
    firstAt x P m (reqs c) k = birthStep x n s := by
  obtain ⟨j, r, hj, h1, h2, h3⟩ := h
  exact birth_here N hj h1 h2 h3

theorem jump_here {k r} (hk : (reqs c)[k]? = some r) (hr : r.isJump = true) : Here c x P m r.address (firstAt x P m (reqs c) k) :=
  (moves_here (n := r.address) ⟨hk, rfl, .inr hr⟩).1

/-- A disk with a working piece is one with a piece of its own. -/
theorem Busy.here (N : Nice c x P m) (h : Busy c n) : ∃ T, Here c x P m n T := by
  obtain ⟨j, r, hj, h1, h2, h3⟩ := h
  rcases under_strict h3 with rfl | ⟨s, hs⟩
  · exact ⟨_, j, r, hj, rfl, h1, h2, .inl rfl⟩
  · obtain ⟨k, r', hk, rfl, hr, -⟩ := birth_here N hj h1 h2 hs
    exact ⟨_, jump_here hk hr⟩

theorem Busy.up {s} (h : Busy c (child n s)) : Busy c n := by
  obtain ⟨j, r, hj, h1, h2, h3⟩ := h
  exact ⟨j, r, hj, h1, h2, .trans (.single ⟨s, rfl⟩) h3⟩

/-- **The disk of a busy caller has a fair rim.** -/
theorem rim_fair (N : Nice c x P m) (hb : Busy c n) {d} (hd : mosaicCaller x n = some d) :
    Fair c x P m ((reqs c).length + 2) (full d.disk.boundary) := by
  have hch : ∀ i ∈ centrals (reqs c), ∃ r, (reqs c)[i]? = some r ∧ r.isChunk = true := fun i hi => by
    obtain ⟨t, u, h⟩ := mem_centrals.1 hi; exact ⟨_, h, rfl⟩
  obtain ⟨G1, G2⟩ := good_slices (x := x) (P := P) (m := m) hch
  have hl : (full d.disk.boundary).1 = d.disk.filling.1 := by simp [full, P656.boundary_length]
  rcases child_cases n with rfl | rfl | ⟨n, s, rfl⟩
  · obtain ⟨pair, hp⟩ := cut_of hd
    have hdd : d = freshCaller x.2.1 pair.1 true := by simpa [mosaicCaller, hp] using hd.symm
    refine ((fair_good G1).mono (by omega)).congr ?_ fun w _ => ?_
    · rw [hl, hdd]; dsimp only; rw [(central_lengths N.adm hp).1, ← (P874.central_split x hp).2.1]; rfl
    · dsimp only; rw [(root_slots N.adm hp w).1, hdd]; rfl
  · obtain ⟨pair, hp⟩ := cut_of hd
    have hdd : d = freshCaller x.2.1 pair.2 true := by simpa [mosaicCaller, hp, descendMosaicCaller] using hd.symm
    refine ((fair_good G2).mono (by omega)).congr ?_ fun w _ => ?_
    · rw [hl, hdd]; dsimp only; rw [(central_lengths N.adm hp).2, ← (P874.central_split x hp).2.2.1]; rfl
    · dsimp only; rw [(root_slots N.adm hp w).2, hdd]; rfl
  · obtain ⟨e, d', hd', he, hde, -⟩ := birth_data hd
    obtain ⟨k, r, hk, ha, hr, hf⟩ := hb.birth N
    refine (fair_good ((jump_change N.adm hk ha hr).2 e (hf ▸ he))).congr (by rw [hl, hde]) fun w _ => by rw [hde]; rfl

/-- The key of a mark which the chart records. -/
theorem mark_fair (N : Nice c x P m) {a : S12.Address} (h : (a, 0) ∈ c.key.marks) {d} (hd : mosaicCaller x a = some d) :
    Fair c x P m 0 (crn d.disk.boundary d.sourceIndex) := by
  have hk : S12.CoordinateKey.freshMark (Encodable.encode a) 0 ∈ c.key.schema.first :=
    List.mem_append_right _ (List.mem_map.2 ⟨(a, 0), h, rfl⟩)
  have hi := List.idxOf_lt_length_iff.mpr hk
  have he : c.key.schema.first[(⟨_, hi⟩ : Fin c.key.schema.first.length)] = .freshMark (Encodable.encode a) 0 := List.getElem_idxOf hi
  refine ⟨.first ⟨_, hi⟩, by simp [box1], ?_, fun w _ => ?_⟩
  · simp only [S12.SlotExpression.eval, chartCoordinates]
    rw [he]
    simp [birthMarkValue, hd]
  · change keyCount c.key.requests x P m c.key.schema.first[(⟨_, hi⟩ : Fin c.key.schema.first.length)] w = _
    rw [he]
    simp [keyCount, markCount, hd, crn]

/-- Requests which record the source of their caller. -/
theorem fresh_marks (N : Nice c x P m) {j : ℕ} {r : MosaicRequest} (hj : (reqs c)[j]? = some r) (h1 : ¬ IsCentral r) (h2 : ∀ a, r ≠ .terminal a .start) {d}
    (hd : mosaicCaller x r.address = some d) (hf : d.fresh = true) : (r.address, 0) ∈ c.key.marks := by
  have hr := List.mem_of_getElem? hj
  have hp : poolBirth x r.address = r.address := by
    have hJ : P964.LastFresh x r.address r.address.length :=
      ⟨le_rfl, by rw [List.take_length, hd]; simp [hf], fun i a b => by omega⟩
    rw [P964.poolBirth_eq hd (N.pre r hr) hJ, List.take_length]
  rw [N.marks]
  refine List.mem_dedup.2 (List.mem_flatMap.2 ⟨r, hr, ?_⟩)
  have : (r.address, 0) ∈ callerMarkKeys x r.address := by simp [callerMarkKeys, hp]
  cases r with
  | central t u => exact (h1 ⟨t, u, rfl⟩).elim
  | terminal a t =>
    cases t with
    | start => exact (h2 a rfl).elim
    | _ => exact this
  | _ => exact this

theorem stale_source {d} (hd : mosaicCaller x n = some d) (hf : d.fresh = false) : d.sourceIndex = 0 := by
  rcases child_cases n with rfl | rfl | ⟨n, s, rfl⟩
  · obtain ⟨pair, hp⟩ := cut_of hd
    have hdd : d = freshCaller x.2.1 pair.1 true := by simpa [mosaicCaller, hp] using hd.symm
    rw [hdd] at hf; cases hf
  · obtain ⟨pair, hp⟩ := cut_of hd
    have hdd : d = freshCaller x.2.1 pair.2 true := by simpa [mosaicCaller, hp, descendMosaicCaller] using hd.symm
    rw [hdd] at hf; cases hf
  · obtain ⟨c', e, -, -, rfl⟩ := P1647.birth_full hd
    rcases P957.detached_shape x.2.1 c' e with ⟨pos, h'⟩ | ⟨-, h'⟩
    · rw [h'] at hf; cases hf
    · rw [h']

/-- A caller whose source is recorded, or which keeps its root as source. -/
def Known (c : FiniteChartCode) (x : PalmSample) (n : S12.Address) : Prop :=
  (∃ (j : ℕ) (r : MosaicRequest), (reqs c)[j]? = some r ∧ ¬ IsCentral r ∧ (∀ a, r ≠ .terminal a .start) ∧ r.address = n) ∨
    ∃ d, mosaicCaller x n = some d ∧ d.fresh = false

theorem known_child (N : Nice c x P m) {s} (hb : Busy c (child n s)) : Known c x n := by
  obtain ⟨k, r, hk, ha, hr, -⟩ := hb.birth N
  exact .inl ⟨k, r, hk, by rintro ⟨_, _, rfl⟩; (cases hr), by rintro _ rfl; (cases hr), ha⟩

theorem source_fair (N : Nice c x P m) (hn : Known c x n) {d} (hd : mosaicCaller x n = some d) :
    Fair c x P m 0 (crn d.disk.boundary d.sourceIndex) := by
  cases hf : d.fresh with
  | false => rw [stale_source hd hf, crn_zero]; exact fair_zero
  | true =>
    rcases hn with ⟨j, r, hj, h1, h2, rfl⟩ | ⟨d', hd', hf'⟩
    · exact mark_fair N (fresh_marks N hj h1 h2 hd hf) hd
    · obtain rfl := Option.some.inj (hd.symm.trans hd')
      rw [hf] at hf'; cases hf'

/-- **From the rim to the first state.** -/
theorem slot_first (N : Nice c x P m) (hb : Busy c n) (hn : Known c x n) {d} (hd : mosaicCaller x n = some d) {r v : ℕ}
    (hr : d.disk.boundary[r]? = some v) : ∃ z U, mosaicState x n 0 = some z ∧ z.disk = d.disk ∧ Slot z v U ∧
      Near c x P m ((reqs c).length + 5) U (crn d.disk.boundary r) := by
  obtain ⟨T, H⟩ := hb.here N
  obtain ⟨z, hz, vz, az⟩ := here_state N (here_zero N H)
  obtain ⟨d', hd', h0⟩ := trace_pos N (here_named H)
  obtain rfl := Option.some.inj (hd.symm.trans hd')
  have hz' := P874.requestState_zero hd
  obtain rfl := Option.some.inj (hz.symm.trans hz')
  have hB : (P874.start x d).disk = d.disk := rfl
  have hv : v ∈ (P874.start x d).disk.boundary := List.mem_of_getElem? hr
  obtain ⟨U, hU⟩ := slot_exists vz hv
  refine ⟨_, U, hz, rfl, hU, ?_⟩
  have ha : (P874.start x d).disk.boundary[d.sourceIndex]? = some (P874.start x d).frame.active := by
    obtain ⟨z', R, hR⟩ := P1647.rim_of hd h0
    obtain rfl := Option.some.inj (hz.symm.trans R.state)
    have h1 := R.source.2.2
    have h2 : (P965.sourceAt x n).toNat = d.sourceIndex := by simp [P965.sourceAt, hd]
    rw [h2] at h1; exact h1
  exact (near_turn vz hr ha hU (rim_fair N hb hd) ((source_fair N hn hd).mono (Nat.zero_le _))).symm

end CriticalFK.P1684
