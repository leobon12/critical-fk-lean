import CriticalFK.P1343Keep
import CriticalFK.P1481

/-! P1343: what a ring slice of a valid mosaic reads, and: an inner slot of one slice occurs in no
other slot list of a slice. Hence `atomE` is a unit vector. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1343
open I01 S03 P872 P873 P865 P880

variable {x : PalmSample} {P : ℝ} {q : MosaicRequests} {m : MosaicMarks}

def cut : MosaicRequest → ℚ
  | .face _ ε | .chunk _ ε _ _ => ε
  | _ => 0

theorem chunkSlots_eq (p : MosaicPiece x) (o : Bool) :
    chunkSlots p o = slots p.panel p.outerStart p.outerStop o := rfl

/-- A designated face step, with its size. -/
theorem jump_read {n : S12.Address} {κ : ℚ} {k l : ℕ} {e} (h : mosaicJump x n P κ true k = some (l, e)) :
    (mosaicTrace x n)[l]? = some e ∧ ∃ side runs, e.step = .face side runs ∧ (κ:ℝ) * P < max runs.length runs.sum := by
  obtain ⟨j', h1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨e', h2, h⟩ := Option.bind_eq_some_iff.mp h
  cases Option.some.inj h
  refine ⟨h2, ?_⟩
  have h3 := (List.mem_filter.mp (List.mem_of_getElem? h1)).2
  rw [h2] at h3
  cases hs : e.step with
  | bridge s j => simp [hs] at h3
  | face s runs => exact ⟨s, runs, rfl, by simpa [hs] using h3⟩

theorem ring_data {i : ℕ} {r : MosaicRequest} (hr : isRing r = true) (hv : (readMosaicPiece x P q m i r).Valid P q m) :
    ∃ (c : _) (l : ℕ) (z : _) (e : PeelEvent (ST1.representative x.2.1.1.1)) (side : F14.Side) (runs : List ℕ),
      mosaicCaller x r.address = some c ∧ mosaicState x r.address l = some z ∧
      (mosaicTrace x r.address)[l]? = some e ∧ e.step = .face side runs ∧
      (readMosaicPiece x P q m i r).first = l ∧ (readMosaicPiece x P q m i r).last = l + 1 ∧
      (readMosaicPiece x P q m i r).panel = facePanel x.2.1 z e ∧
      (readMosaicPiece x P q m i r).outerStart = ⌊(runs.length:ℝ) * (P1481.ends m r).1⌋₊ ∧
      (readMosaicPiece x P q m i r).outerStop = ⌊(runs.length:ℝ) * (P1481.ends m r).2⌋₊ ∧
      (readMosaicPiece x P q m i r).outerStart < (readMosaicPiece x P q m i r).outerStop ∧
      (readMosaicPiece x P q m i r).outerStop ≤ runs.length ∧
      0 < cut r ∧ (cut r:ℝ) * P < max runs.length runs.sum := by
  have main : ∀ {n κ k l e}, mosaicJump x n P κ true k = some (l, e) → (mosaicState x n l).isSome →
      ∃ c z side runs, mosaicCaller x n = some c ∧ mosaicState x n l = some z ∧ (mosaicTrace x n)[l]? = some e ∧
        e.step = .face side runs ∧ 0 < runs.length ∧ (κ:ℝ) * P < max runs.length runs.sum := by
    intro n κ k l e h hs
    obtain ⟨h1, side, runs, h2, h3⟩ := jump_read h
    obtain ⟨c, hc⟩ := P1118.caller_of_trace h1
    obtain ⟨z, hz, hpe, -⟩ := step_data hc h1
    exact ⟨c, z, side, runs, hc, hz, h1, h2, (event_face hpe h2).1, h3⟩
  cases r with
  | face n κ =>
    unfold readMosaicPiece at hv ⊢
    dsimp only [MosaicRequest.address] at hv ⊢
    cases hj : mosaicJump x n P κ true (m.2[i]?.getD 0) with
    | none => rw [hj] at hv; exact absurd hv.2.1 (by simp)
    | some je =>
      obtain ⟨l, e⟩ := je
      rw [hj] at hv
      obtain ⟨-, h1, -, h2, -⟩ := hv
      dsimp only at h1 h2 ⊢
      obtain ⟨c, z, side, runs, a1, a2, a3, a4, a5, a6⟩ := main hj h1
      refine ⟨c, l, z, e, side, runs, a1, a2, a3, a4, rfl, rfl, by simp [MosaicPiece.panel, a2], ?_, ?_, ?_, ?_, h2, a6⟩ <;>
        simp [P1481.ends, a4, a5]
  | chunk n κ t u =>
    unfold readMosaicPiece at hv ⊢
    dsimp only [MosaicRequest.address] at hv ⊢
    cases hj : mosaicJump x n P κ true (m.2[i]?.getD 0) with
    | none => rw [hj] at hv; exact absurd hv.2.1 (by simp)
    | some je =>
      obtain ⟨l, e⟩ := je
      rw [hj] at hv
      obtain ⟨-, h1, -, h2, -, -, -, -, -, -, h5, -, h6⟩ := hv
      dsimp only at h1 h2 h5 h6 ⊢
      obtain ⟨c, z, side, runs, a1, a2, a3, a4, a5, a6⟩ := main hj h1
      obtain ⟨e', he', side', runs', hs', hle⟩ := h6
      obtain rfl := List.mem_singleton.mp he'
      rw [a4] at hs'; cases hs'
      rw [a4] at h5 hle
      refine ⟨c, l, z, e', side, runs, a1, a2, a3, a4, rfl, rfl, by simp [MosaicPiece.panel, a2], ?_, ?_, ?_, ?_, h2, a6⟩
      · simp [P1481.ends, a4]
      · simp [P1481.ends, a4]
      · rw [a4]; exact h5
      · rw [a4]; exact hle
  | _ => cases hr

theorem isChunk_cases {r : MosaicRequest} (h : r.isChunk = true) : isRing r = true ∨ ∃ t u, r = .central t u := by
  cases r <;> simp_all [MosaicRequest.isChunk, isRing]

theorem central_data {i : ℕ} {t u : MosaicTime} (hv : (readMosaicPiece x P q m i (.central t u)).Valid P q m) :
    (readMosaicPiece x P q m i (.central t u)).panel = centralPanel x ∧
    (readMosaicPiece x P q m i (.central t u)).outerStart = ⌊(palmBlue x:ℝ) * mosaicTime m t⌋₊ ∧
    (readMosaicPiece x P q m i (.central t u)).outerStop = ⌊(palmBlue x:ℝ) * mosaicTime m u⌋₊ ∧
    (readMosaicPiece x P q m i (.central t u)).outerStart < (readMosaicPiece x P q m i (.central t u)).outerStop ∧
    (readMosaicPiece x P q m i (.central t u)).outerStop ≤ palmBlue x :=
  ⟨rfl, rfl, rfl, hv.2.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.2⟩

/-- The central ring exists as soon as a piece is valid. -/
theorem cut_exists {i : ℕ} {r : MosaicRequest} (hv : (readMosaicPiece x P q m i r).Valid P q m)
    (hr : r.isChunk = true) : ∃ pair, embeddedCut (markedLoop x) = some pair := by
  rcases isChunk_cases hr with h | ⟨t, u, rfl⟩
  · obtain ⟨c, -, -, -, -, -, hc, -⟩ := ring_data h hv
    exact cut_of hc
  · obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hv.2.1
    change mosaicState x [] 0 = some z at hz
    obtain ⟨c, hc⟩ := P1118.caller_of_state hz
    exact cut_of hc

theorem chunk_tidy {i : ℕ} {r : MosaicRequest} (hr : r.isChunk = true)
    (hv : (readMosaicPiece x P q m i r).Valid P q m) : Tidy (readMosaicPiece x P q m i r).panel := by
  obtain ⟨pair, hp⟩ := cut_exists hv hr
  rcases isChunk_cases hr with h | ⟨t, u, rfl⟩
  · obtain ⟨c, l, z, e, side, runs, hc, hz, he, hs, -, -, hP, -⟩ := ring_data h hv
    obtain ⟨z', hz', hpe, -⟩ := step_data hc he
    cases hz.symm.trans hz'
    rw [hP]; exact (face_tidy hpe hs).1
  · exact (central_tidy hp).1

/-- The labels of a slice of an exposed ring. -/
theorem chunk_label {i : ℕ} {r : MosaicRequest} (hr : isRing r = true) (hv : (readMosaicPiece x P q m i r).Valid P q m)
    {o : Bool} {v : ℕ} (h : v ∈ chunkSlots (readMosaicPiece x P q m i r) o) :
    RingLabel x r.address (readMosaicPiece x P q m i r).first v := by
  obtain ⟨c, l, z, e, side, runs, hc, hz, he, hs, h1, -, hP, -⟩ := ring_data hr hv
  obtain ⟨z', hz', hpe, -⟩ := step_data hc he
  cases hz.symm.trans hz'
  rw [chunkSlots_eq, hP] at h
  obtain ⟨j, -, hj⟩ := mem_slots.1 h
  rw [h1]
  exact ⟨z, e, hz, he, (label_sits hpe hs hj).1⟩

theorem occurs_of {i : ℕ} {r : MosaicRequest} (hi : q[i]? = some r) (hr : ¬ IsCentral r) : Occurs q r.address :=
  ⟨r, List.mem_of_getElem? hi, hr, .refl⟩

/-- **Two slices have no common slot.** -/
theorem chunk_apart (A : Fine x P q m) (U : Unique x q) {i j : ℕ} {r s : MosaicRequest} (hi : q[i]? = some r)
    (hj : q[j]? = some s) (hij : i ≠ j) (hr : r.isChunk = true) (hs : s.isChunk = true) {o o' : Bool} {v : ℕ}
    (h : v ∈ chunkSlots (readMosaicPiece x P q m i r) o) (h' : v ∈ chunkSlots (readMosaicPiece x P q m j s) o') :
    False := by
  have hv := A.valid i r hi
  have hw := A.valid j s hj
  have hS := A.separate i r j s hi hj hij
  obtain ⟨pair, hp⟩ := cut_exists hv hr
  have hcen : ∀ {k t u o}, v ∈ chunkSlots (readMosaicPiece x P q m k (.central t u)) o →
      v ∈ pair.1.boundary ∨ v ∈ pair.2.boundary := by
    intro k t u o h
    obtain ⟨j, -, hj⟩ := mem_slots.1 (chunkSlots_eq _ _ ▸ h)
    have := (central_tidy hp).2.2 j v hj
    cases ho : (centralPanel x).outerBase j
    · exact Or.inr (this.2 ho)
    · exact Or.inl (this.1 ho)
  rcases isChunk_cases hr with hr' | ⟨t, u, rfl⟩ <;> rcases isChunk_cases hs with hs' | ⟨t', u', rfl⟩
  · obtain ⟨c, l, z, e, side, runs, hc, hz, he, hst, h1, h1', hP, -⟩ := ring_data hr' hv
    obtain ⟨c', l', z', e', side', runs', hc', hz', he', hst', h2, h2', hP', -⟩ := ring_data hs' hw
    have k1 := chunk_label hr' hv h
    have k2 := chunk_label hs' hw h'
    by_cases hne : (r.address, (readMosaicPiece x P q m i r).first) = (s.address, (readMosaicPiece x P q m j s).first)
    · obtain ⟨ha, hl⟩ := Prod.mk.inj hne
      have hpan : (readMosaicPiece x P q m i r).panel = (readMosaicPiece x P q m j s).panel := by
        rw [h1, h2] at hl
        subst hl
        rw [← ha] at hz' he'
        cases hz.symm.trans hz'
        cases he.symm.trans he'
        rw [hP, hP']
      have T := chunk_tidy hr hv
      rw [chunkSlots_eq] at h h'
      rw [← hpan] at h'
      obtain ⟨-, k3, k4⟩ := slots_apart T h h'
      have hsep : (readMosaicPiece x P q m i r).outerStop ≤ (readMosaicPiece x P q m j s).outerStart ∨
          (readMosaicPiece x P q m j s).outerStop ≤ (readMosaicPiece x P q m i r).outerStart := by
        unfold MosaicPiece.Separate at hS
        rw [request_eq, request_eq] at hS
        cases r <;> simp only [isRing, Bool.false_eq_true] at hr' <;>
          cases s <;> simp only [isRing, Bool.false_eq_true] at hs' <;>
          (rcases hS ha with k | k | k
           · omega
           · omega
           · exact k.2.2.2)
      omega
    · exact ring_clash U (occurs_of hi (ring_jump hr').2) (occurs_of hj (ring_jump hs').2) hc hc' hne k1 k2
  · obtain ⟨c, -, -, -, -, -, hc, -⟩ := ring_data hr' hv
    exact central_clash hp hc (chunk_label hr' hv h) (hcen h')
  · obtain ⟨c, -, -, -, -, -, hc, -⟩ := ring_data hs' hw
    exact central_clash hp hc (chunk_label hs' hw h') (hcen h)
  · obtain ⟨-, k3, k4⟩ := slots_apart (central_tidy hp).1 (chunkSlots_eq _ _ ▸ h) (chunkSlots_eq _ _ ▸ h')
    unfold MosaicPiece.Separate at hS
    rw [request_eq, request_eq] at hS
    change _ ≤ _ ∨ _ ≤ _ at hS
    omega

/-- The request behind a slice number. -/
theorem chunk_piece {h : ℕ} {a : ℕ} {p : MosaicPiece x} (hp : pieceWithChunk (finiteMosaicPieces x P h m) a = some p) :
    ∃ i r, (mosaicRequests h)[i]? = some r ∧ r.isChunk = true ∧ p = readMosaicPiece x P (mosaicRequests h) m i r := by
  obtain ⟨h1, h2⟩ := List.mem_filter.1 (List.mem_of_getElem? hp)
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp h1
  rw [pieces_get, pieceAt] at hi
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hi
  exact ⟨i, r, hr, by simpa [request_eq] using h2, rfl⟩

/-- Slices with different numbers have no common slot. -/
theorem numbers_apart {h : ℕ} (A : Fine x P (mosaicRequests h) m) (U : Unique x (mosaicRequests h)) {a a' : ℕ}
    (haa : a ≠ a') {p p' : MosaicPiece x} (hp : pieceWithChunk (finiteMosaicPieces x P h m) a = some p)
    (hp' : pieceWithChunk (finiteMosaicPieces x P h m) a' = some p') {o o' : Bool} {v : ℕ}
    (hv : v ∈ chunkSlots p o) (hv' : v ∈ chunkSlots p' o') : False := by
  have hg : ∀ i r, (mosaicRequests h)[i]? = some r →
      (finiteMosaicPieces x P h m)[i]? = some (readMosaicPiece x P (mosaicRequests h) m i r) := by
    intro i r hr; rw [pieces_get, pieceAt, hr]; rfl
  have key : (finiteMosaicPieces x P h m).Pairwise fun p p' => p.request.isChunk = true → p'.request.isChunk = true →
      ∀ o o' v, v ∈ chunkSlots p o → v ∈ chunkSlots p' o' → False := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hl : (finiteMosaicPieces x P h m).length = (mosaicRequests h).length := by simp [finiteMosaicPieces]
    have e1 := List.getElem?_eq_getElem (hl ▸ hi)
    have e2 := List.getElem?_eq_getElem (hl ▸ hj)
    have f1 := (List.getElem?_eq_getElem hi).symm.trans (hg i _ e1)
    have f2 := (List.getElem?_eq_getElem hj).symm.trans (hg j _ e2)
    rw [Option.some.inj f1, Option.some.inj f2, request_eq, request_eq]
    exact fun k1 k2 o o' v k3 k4 => chunk_apart A U e1 e2 hij.ne k1 k2 k3 k4
  have key' := key.filter (fun p => p.request.isChunk)
  unfold pieceWithChunk at hp hp'
  obtain ⟨b1, b2⟩ := List.getElem?_eq_some_iff.mp hp
  obtain ⟨b1', b2'⟩ := List.getElem?_eq_some_iff.mp hp'
  have c1 := (List.mem_filter.1 (List.mem_of_getElem? hp)).2
  have c2 := (List.mem_filter.1 (List.mem_of_getElem? hp')).2
  rw [List.pairwise_iff_getElem] at key'
  rcases Nat.lt_or_gt_of_ne haa with k | k
  · have := key' a a' b1 b1' k
    rw [b2, b2'] at this
    exact this c1 c2 o o' v hv hv'
  · have := key' a' a b1' b1 k
    rw [b2, b2'] at this
    exact this c2 c1 o' o v hv' hv

theorem count_none {l : List ℕ} {v : ℕ} (h : v ∉ l) : countSlot l v = 0 := by
  unfold countSlot; rw [List.count_eq_zero_of_not_mem h]; rfl

/-- **An inner slot of the slice `a` gives the unit vector.** -/
theorem atomE_single {c : FiniteChartCode} (hx : finiteMosaicAdmissible x P c.key.requests m)
    (a : Fin c.key.schema.chunks) {p : MosaicPiece x}
    (hp : pieceWithChunk (finiteMosaicPieces x P c.key.requests m) a = some p) {v : ℕ} (hv : v ∈ chunkSlots p false) :
    atomE c x P m v = Pi.single a 1 := by
  have A := fine_of hx
  have U := unique_of hx
  funext a'
  unfold atomE chunkCount
  by_cases haa : a' = a
  · subst haa
    obtain ⟨i, r, hi, hr, rfl⟩ := chunk_piece hp
    have T := chunk_tidy hr (A.valid i r hi)
    have h1 : v ∉ chunkSlots (readMosaicPiece x P (mosaicRequests c.key.requests) m i r) true := fun h =>
      absurd (slots_apart T hv h).1 (by decide)
    have h2 : countSlot (chunkSlots (readMosaicPiece x P (mosaicRequests c.key.requests) m i r) false) v = 1 := by
      have hn : (chunkSlots (readMosaicPiece x P (mosaicRequests c.key.requests) m i r) false).Nodup := slots_nodup T _ _ _
      unfold countSlot
      rw [List.count_eq_one_of_mem hn hv]; rfl
    rw [hp, Option.map_some, Option.map_some, Option.getD_some, Option.getD_some, count_none h1, h2, Pi.single_eq_same]
    rfl
  · rw [Pi.single_eq_of_ne haa]
    cases hp' : pieceWithChunk (finiteMosaicPieces x P c.key.requests m) a' with
    | none => rfl
    | some p' =>
      have h0 : ∀ o, v ∉ chunkSlots p' o := fun o h =>
        numbers_apart A U (fun h => haa (Fin.ext h.symm)) hp hp' hv h
      rw [Option.map_some, Option.map_some, Option.getD_some, Option.getD_some, count_none (h0 _), count_none (h0 _)]
      rfl

end CriticalFK.P1343
