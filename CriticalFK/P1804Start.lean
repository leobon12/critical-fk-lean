import CriticalFK.P1804Ring

/-! P1804: the slices before and after a given one are the same in every realization, for a designated ring (`ring_place`) and for the central ring
(`central_place`); so the beginning of a slice is affine, on the outer and on the inner side. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1804
open I01 S08 S03 P799 P873 P872 P866 P1649 P1514
open P865 hiding reqs
open P965 (arc innerBefore)

variable {x : PalmSample} {P : ℝ} {m : MosaicMarks} {n a : S12.Address} {c : FiniteChartCode}

/-! ### The central ring -/

theorem inner_center {q : MosaicRequests} (A : Adm x P q m) {pair} (hp : embeddedCut (markedLoop x) = some pair) {j : ℕ} (hj : j ∈ centrals q) :
    st x P m q j < sp x P m q j ∧ sp x P m q j ≤ palmBlue x ∧
    innerAt x P m q j = (innerBefore (centralPanel x) (sp x P m q j) : ℤ) - innerBefore (centralPanel x) (st x P m q j) := by
  obtain ⟨t, u, hq⟩ := mem_centrals.1 hj
  have hv := A.valid j _ hq
  have h1 := hv.2.2.2
  rw [request_eq] at h1
  obtain ⟨-, -, -, -, -, -, h2, h3⟩ := h1
  have e1 := P1681.inner_central hp (h2.le.trans h3)
  have e2 := P1681.inner_central hp h3
  have split : ((List.finRange (centralPanel x).length).filter fun i => 0 ≤ (centralPanel x).baseIndex i ∧
        (centralPanel x).baseIndex i < (readMosaicPiece x P q m j (.central t u)).outerStop).length =
      ((List.finRange (centralPanel x).length).filter fun i => 0 ≤ (centralPanel x).baseIndex i ∧
        (centralPanel x).baseIndex i < (readMosaicPiece x P q m j (.central t u)).outerStart).length +
      ((List.finRange (centralPanel x).length).filter fun i => (readMosaicPiece x P q m j (.central t u)).outerStart ≤ (centralPanel x).baseIndex i ∧
        (centralPanel x).baseIndex i < (readMosaicPiece x P q m j (.central t u)).outerStop).length := by
    generalize List.finRange (centralPanel x).length = l
    induction l with
    | nil => rfl
    | cons b l ih =>
      simp only [List.filter_cons]
      by_cases h4 : (centralPanel x).baseIndex b < (readMosaicPiece x P q m j (.central t u)).outerStart
      · have h5 := h4.trans h2
        have h6 := not_le.2 h4
        simp [h4, h5, h6] at ih ⊢; omega
      · by_cases h5 : (centralPanel x).baseIndex b < (readMosaicPiece x P q m j (.central t u)).outerStop
        · have h6 := not_lt.1 h4
          simp [h4, h5, h6] at ih ⊢; omega
        · simp [h4, h5] at ih ⊢; omega
  rw [st_eq hq, sp_eq hq]
  refine ⟨h2, h3, ?_⟩
  simp only [innerAt, pieceAt, hq, Option.map_some, Option.getD_some, MosaicPiece.innerCount, request_eq, MosaicPiece.outerCount]
  have mono := P1648.inner_mono (centralPanel x) h2.le
  omega

theorem central_parts {q : MosaicRequests} (A : Adm x P q m) {pair} (hp : embeddedCut (markedLoop x) = some pair) {i0 : ℕ} (h0 : i0 ∈ centrals q) :
    (st x P m q i0 : ℤ) = ∑ j ∈ (centrals q).filter (fun j => st x P m q j < st x P m q i0), outerAt x P m q j ∧
    (innerBefore (centralPanel x) (st x P m q i0) : ℤ) = ∑ j ∈ (centrals q).filter (fun j => st x P m q j < st x P m q i0), innerAt x P m q j := by
  have B := before_after (T := centrals q) (a := st x P m q) (b := sp x P m q) (N := palmBlue x) (fun j hj => (inner_center A hp hj).1)
    (fun i hi j hj hij => by
      obtain ⟨t, u, hi'⟩ := mem_centrals.1 hi
      obtain ⟨t', u', hj'⟩ := mem_centrals.1 hj
      rw [st_eq hi', st_eq hj', sp_eq hi', sp_eq hj']
      exact A.separate i _ j _ hi' hj' hij)
    (fun j hj => (inner_center A hp hj).2.1)
    (fun o ho => by
      obtain ⟨k, rfl⟩ := (central_panel hp).2.2.1 o ho
      obtain ⟨j, hj, h⟩ := central_full A hp k
      obtain ⟨t, u, hj'⟩ := mem_centrals.1 hj
      rw [span_eq hj', Finset.mem_Ico] at h
      exact ⟨j, hj, by rw [st_eq hj']; exact h.1, by rw [sp_eq hj']; exact h.2⟩) h0
  constructor
  · rw [Finset.sum_congr rfl fun j hj => outer_diff (mem_centrals.1 (Finset.mem_filter.1 hj).1).choose_spec.choose_spec
      (inner_center A hp (Finset.mem_filter.1 hj).1).1, (B fun o => (o : ℤ)).1]; simp
  · rw [Finset.sum_congr rfl fun j hj => (inner_center A hp (Finset.mem_filter.1 hj).1).2.2,
      (B fun o => (innerBefore (centralPanel x) o : ℤ)).1]
    rw [show innerBefore (centralPanel x) 0 = 0 from P1683.before_zero _]; simp

/-! ### The same slices -/

theorem first_eq (i : ℕ) : firstAt x P m (reqs c) i = firstStep c x P m i := by
  rw [firstStep, piece, pieces_get]; rfl
theorem st_slice (i : ℕ) : st x P m (reqs c) i = sliceStart c x P m i := by
  rw [sliceStart, piece, pieces_get]; rfl

variable {x' : PalmSample} {P' : ℝ} {m' : MosaicMarks}

theorem same_first (W : SameWalk c x P m x' P' m') {i j : ℕ} (hi : i ∈ rings (reqs c) n) (hj : j ∈ rings (reqs c) n) :
    firstAt x P m (reqs c) j = firstAt x P m (reqs c) i ↔ firstAt x' P' m' (reqs c) j = firstAt x' P' m' (reqs c) i := by
  obtain ⟨r, hr, h1, h2⟩ := mem_rings.1 hi
  obtain ⟨r', hr', h1', h2'⟩ := mem_rings.1 hj
  have mv : ∀ {r}, isRing r = true → moves r = true := fun {r} h => by cases r <;> simp_all [isRing, moves]
  have a1 := W.order i j r r' hr hr' (mv h1) (mv h1') (h2.trans h2'.symm)
  have a2 := W.order j i r' r hr' hr (mv h1') (mv h1) (h2'.trans h2.symm)
  simp only [first_eq]
  omega

theorem same_start (W : SameWalk c x P m x' P' m') {i j : ℕ} (hi : i ∈ rings (reqs c) n) (hj : j ∈ rings (reqs c) n)
    (h : firstAt x P m (reqs c) j = firstAt x P m (reqs c) i) :
    (st x P m (reqs c) j < st x P m (reqs c) i ↔ st x' P' m' (reqs c) j < st x' P' m' (reqs c) i) ∧
    (st x P m (reqs c) i < st x P m (reqs c) j ↔ st x' P' m' (reqs c) i < st x' P' m' (reqs c) j) := by
  obtain ⟨r, hr, h1, h2⟩ := mem_rings.1 hi
  obtain ⟨r', hr', h1', h2'⟩ := mem_rings.1 hj
  have mv : ∀ {r}, isRing r = true → moves r = true := fun {r} h => by cases r <;> simp_all [isRing, moves]
  rw [first_eq, first_eq] at h
  have a1 := W.ring i j r r' hr hr' (chunk_of_ring h1) (chunk_of_ring h1') (by rw [mv h1, mv h1']) (h2.trans h2'.symm) h.symm
  have a2 := W.ring j i r' r hr' hr (chunk_of_ring h1') (chunk_of_ring h1) (by rw [mv h1, mv h1']) (h2'.trans h2.symm) h
  simp only [st_slice]
  omega

/-- Whether a slice has inner slots does not depend on the realization. -/
theorem inner_zero (hx : c.Realized x P m) (hx' : c.Realized x' P' m') {i r} (hi : (reqs c)[i]? = some r) (hr : r.isChunk = true)
    (hc : ∃ pair, embeddedCut (markedLoop x) = some pair) (hc' : ∃ pair, embeddedCut (markedLoop x') = some pair) :
    innerAt x P m (reqs c) i = 0 ↔ innerAt x' P' m' (reqs c) i = 0 := by
  have key : ∀ {x P m}, c.Realized x P m → (∃ pair, embeddedCut (markedLoop x) = some pair) →
      (innerAt x P m (reqs c) i = 0 ↔ chartInterface x P c.key.requests m (i, true, 1) = []) := by
    intro x P m hx ⟨pair, hp⟩
    have A : Adm x P (reqs c) m := adm_of hx.1
    have hv := A.valid i r hi
    have arc0 : ∀ (B : List ℕ) (f : ℕ → ℕ) (u v : ℕ), (arc B f u v).zipIdx = [] ↔ v ≤ u := by
      intro B f u v
      rw [← List.length_eq_zero_iff, List.length_zipIdx, arc, List.length_map, List.length_range']; omega
    by_cases h0 : isRing r = true
    · obtain ⟨z, e, s, runs, h1, h2, h3, h4, h5, -, h6, -⟩ := P1648.face_read hi h0 hv
      have hf : firstAt x P m (reqs c) i = requestStep x P (mosaicRequests c.key.requests) m r.address (.beforeJump i) := by
        simp [requestStep, (jump_step hi (ring_jump h0).1 hv).1]
      have he := h1.2
      rw [← hf] at he
      have hz := h1.1
      rw [← hf] at hz
      obtain ⟨o1, o2⟩ := P1514.ring_outer h0 hv (by rw [← firstAt_eq hi]; exact he) h3
      rw [← o1, ← o2] at h4 h6
      rw [← o2] at h5
      rw [inner_ring hi h0 hv he h3, st_eq hi, sp_eq hi, h6, arc0]
      obtain ⟨d, hd⟩ := caller_of hv (ring_jump h0).2
      obtain ⟨z', hz', hpe, -⟩ := step_data hd he
      cases hz.symm.trans hz'
      obtain ⟨-, -, -, f, k1, k2, k3, -⟩ := P1172.event_face hpe h3
      have hF : ∃ f, FacePanelIdentification x.2.1 z s runs e.child e.after.disk f := ⟨f, k1, k2, k3⟩
      rw [P1681.inner_face h3 hF (h4.le.trans h5), P1681.inner_face h3 hF h5]
      have a1 := P1629.take_le runs (readMosaicPiece x P (reqs c) m i r).outerStart
      have a2 := P1629.take_le runs (readMosaicPiece x P (reqs c) m i r).outerStop
      have a3 : (runs.take (readMosaicPiece x P (reqs c) m i r).outerStart).sum ≤ (runs.take (readMosaicPiece x P (reqs c) m i r).outerStop).sum := by
        have := P1629.take_le (runs.take (readMosaicPiece x P (reqs c) m i r).outerStop) (readMosaicPiece x P (reqs c) m i r).outerStart
        rwa [List.take_take, min_eq_left h4.le] at this
      split_ifs <;> omega
    · obtain ⟨t, u, rfl⟩ : ∃ t u, r = .central t u := by cases r <;> simp_all [isRing, MosaicRequest.isChunk]
      obtain ⟨h1, h2, -, h3, -⟩ := P1648.central_read hi hv hp
      rw [(inner_center A hp (mem_centrals.2 ⟨t, u, hi⟩)).2.2, h3, arc0, st_eq hi, sp_eq hi]
      change (innerBefore _ ⌊(palmBlue x : ℝ) * mosaicTime m u⌋₊ : ℤ) - innerBefore _ ⌊(palmBlue x : ℝ) * mosaicTime m t⌋₊ = 0 ↔ _
      have := P1648.inner_mono (centralPanel x) h1.le
      omega
  rw [key hx hc, key hx' hc', empty_same hx hx' (List.getElem?_eq_some_iff.1 hi).1 (.inr rfl)]

theorem inner_nonneg (q : MosaicRequests) (i : ℕ) : 0 ≤ innerAt x P m q i := by
  unfold innerAt
  cases pieceAt x P m q i <;> simp

/-- A finite sum of inner numbers vanishes in all realizations or in none. -/
theorem sum_zero (hx : c.Realized x P m) (hx' : c.Realized x' P' m') (hc : ∃ pair, embeddedCut (markedLoop x) = some pair)
    (hc' : ∃ pair, embeddedCut (markedLoop x') = some pair) {S : Finset ℕ} (hS : ∀ i ∈ S, ∃ r, (reqs c)[i]? = some r ∧ r.isChunk = true) :
    ∑ i ∈ S, innerAt x P m (reqs c) i = 0 ↔ ∑ i ∈ S, innerAt x' P' m' (reqs c) i = 0 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => inner_nonneg _ i, Finset.sum_eq_zero_iff_of_nonneg fun i _ => inner_nonneg _ i]
  refine forall₂_congr fun i hi => ?_
  obtain ⟨r, h1, h2⟩ := hS i hi
  exact inner_zero hx hx' h1 h2 hc hc'

/-- **Beginning of a slice of a designated ring**, in all realizations. -/
theorem ring_place (hS : Steady c) {n : S12.Address} {i0} (h0 : i0 ∈ rings (reqs c) n) (hx : c.Realized x P m) :
    ∃ S S' : Finset ℕ, (∀ i ∈ S, ∃ r, (reqs c)[i]? = some r ∧ r.isChunk = true) ∧ (∀ i ∈ S', ∃ r, (reqs c)[i]? = some r ∧ r.isChunk = true) ∧
      ∀ x' P' m', c.Realized x' P' m' → ∀ (e : PeelEvent (ST1.representative x'.2.1.1.1)) side runs,
        (mosaicTrace x' n)[firstAt x' P' m' (reqs c) i0]? = some e → e.step = .face side runs →
        (st x' P' m' (reqs c) i0 : ℤ) = ∑ j ∈ S, outerAt x' P' m' (reqs c) j ∧
        ((runs.take (st x' P' m' (reqs c) i0)).sum : ℤ) = ∑ j ∈ S, innerAt x' P' m' (reqs c) j ∧
        (runs.sum : ℤ) - (runs.take (sp x' P' m' (reqs c) i0)).sum = ∑ j ∈ S', innerAt x' P' m' (reqs c) j := by
  let T := (rings (reqs c) n).filter fun j => firstAt x P m (reqs c) j = firstAt x P m (reqs c) i0
  have hT : ∀ i ∈ T, ∃ r, (reqs c)[i]? = some r ∧ r.isChunk = true := fun i hi => by
    obtain ⟨r, h1, h2, -⟩ := mem_rings.1 (Finset.mem_filter.1 hi).1
    exact ⟨r, h1, chunk_of_ring h2⟩
  refine ⟨T.filter fun j => st x P m (reqs c) j < st x P m (reqs c) i0, T.filter fun j => st x P m (reqs c) i0 < st x P m (reqs c) j,
    fun i hi => hT i (Finset.mem_filter.1 hi).1, fun i hi => hT i (Finset.mem_filter.1 hi).1, fun x' P' m' hx' e side runs he hs => ?_⟩
  obtain ⟨h1, h2, h3, -⟩ := ring_parts (adm_of hx'.1) h0 he hs
  have W := hS.1 x P m x' P' m' hx hx'
  have e0 : ((rings (reqs c) n).filter fun j => firstAt x' P' m' (reqs c) j = firstAt x' P' m' (reqs c) i0) = T :=
    Finset.filter_congr fun j hj => (same_first W h0 hj).symm
  have e1 : (T.filter fun j => st x' P' m' (reqs c) j < st x' P' m' (reqs c) i0) = T.filter fun j => st x P m (reqs c) j < st x P m (reqs c) i0 :=
    Finset.filter_congr fun j hj => (same_start W h0 (Finset.mem_filter.1 hj).1 (Finset.mem_filter.1 hj).2).1.symm
  have e2 : (T.filter fun j => st x' P' m' (reqs c) i0 < st x' P' m' (reqs c) j) = T.filter fun j => st x P m (reqs c) i0 < st x P m (reqs c) j :=
    Finset.filter_congr fun j hj => (same_start W h0 (Finset.mem_filter.1 hj).1 (Finset.mem_filter.1 hj).2).2.symm
  erw [e0, e1] at h1 h2
  erw [e0, e2] at h3
  exact ⟨h1, h2, h3⟩

/-- **Beginning of a slice of the central ring**, in all realizations. -/
theorem central_place (hS : Steady c) {i0} (h0 : i0 ∈ centrals (reqs c)) (hx : c.Realized x P m) :
    ∃ S : Finset ℕ, (∀ i ∈ S, ∃ r, (reqs c)[i]? = some r ∧ r.isChunk = true) ∧
      ∀ x' P' m', c.Realized x' P' m' → (∃ pair, embeddedCut (markedLoop x') = some pair) →
        (st x' P' m' (reqs c) i0 : ℤ) = ∑ j ∈ S, outerAt x' P' m' (reqs c) j ∧
        (innerBefore (centralPanel x') (st x' P' m' (reqs c) i0) : ℤ) = ∑ j ∈ S, innerAt x' P' m' (reqs c) j := by
  have cen : ∀ i ∈ centrals (reqs c), ∃ t u, (reqs c)[i]? = some (.central t u) := fun i hi => mem_centrals.1 hi
  refine ⟨(centrals (reqs c)).filter fun j => st x P m (reqs c) j < st x P m (reqs c) i0, fun i hi => ?_, fun x' P' m' hx' ⟨pair, hp⟩ => ?_⟩
  · obtain ⟨t, u, h⟩ := cen i (Finset.mem_filter.1 hi).1
    exact ⟨_, h, rfl⟩
  have W := hS.1 x P m x' P' m' hx hx'
  have e1 : ((centrals (reqs c)).filter fun j => st x' P' m' (reqs c) j < st x' P' m' (reqs c) i0) =
      (centrals (reqs c)).filter fun j => st x P m (reqs c) j < st x P m (reqs c) i0 := by
    refine Finset.filter_congr fun j hj => ?_
    obtain ⟨t, u, h1⟩ := cen i0 h0
    obtain ⟨t', u', h2⟩ := cen j hj
    have f0 : ∀ {i t u}, (reqs c)[i]? = some (.central t u) → firstStep c x P m i = 0 := fun h => by rw [← first_eq, firstAt_eq h]; rfl
    have a1 := W.ring i0 j _ _ h1 h2 rfl rfl rfl rfl (by rw [f0 h1, f0 h2])
    simp only [st_slice]
    omega
  have h := central_parts (adm_of hx'.1) hp h0
  rw [e1] at h
  exact h

end CriticalFK.P1804
