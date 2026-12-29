import CriticalFK.P1923Plan
import CriticalFK.P1736
import CriticalFK.P1189Key
import CriticalFK.P1920Whole
import CriticalFK.P1598Walk
import CriticalFK.P874Central

/-! P1961: `P1923.Gap7`, the sizes of the callers at birth are P times linear forms of the scales, up to C P^(3/4). -/
noncomputable section
open Set
open scoped Classical BigOperators
namespace CriticalFK.P1961
open I01 P1923

variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks}

/-- P·lin of the form of one coordinate at the scales of a key is the recorded integer. -/
theorem lin_key (hx : c.Realized x P m) (hP : 1 < P) {i : ℕ} {r : MosaicRequest} (hr : (P1752.reqs c)[i]? = some r)
    {K : S12.CoordinateKey} (hK : K ∈ requestCoordinates (P1752.reqs c) i r) (hn : ∀ b n, K ≠ .freshMark b n) :
    P * lin c (keyForm c K) (keyScales c P (rawChartKey c x P m)) = (mosaicFirstValue x P c.key.requests m K : ℝ) := by
  have hmem : K ∈ c.key.schema.first := P881.key_mem hr hK hn
  obtain ⟨n, hlt, he⟩ := List.getElem_of_mem hmem
  have hnd := P1736.schema_nodup hx
  unfold lin
  rw [Finset.sum_eq_single (⟨n, hlt⟩ : Fin c.firsts)]
  · have h1 : keyForm c K ⟨n, hlt⟩ = 1 := by simp [keyForm, he]
    have h2 : (rawChartKey c x P m).2.2.1 ⟨n, hlt⟩ = mosaicFirstValue x P c.key.requests m K := by
      simp only [rawChartKey, chartCoordinates]
      rw [show c.key.schema.first[(⟨n, hlt⟩ : Fin c.firsts)] = K from he]
      cases K <;> first | rfl | exact absurd rfl (hn _ _)
    rw [h1, one_mul]
    simp only [keyScales, dite_eq_left hlt]
    rw [h2]
    field_simp
  · intro j _ hj
    have : keyForm c K j = 0 := by
      unfold keyForm
      refine ite_eq_right fun h => hj (Fin.ext ?_)
      exact (List.Nodup.getElem_inj_iff hnd (hi := j.2) (hj := hlt)).1 (h.trans he.symm)
    rw [this, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem chunk_key {i : ℕ} {r : MosaicRequest} (h : r.isChunk = true) :
    S12.CoordinateKey.outer (chunkRank (P1752.reqs c) i) ∈ requestCoordinates (P1752.reqs c) i r := by
  cases r <;> simp_all [MosaicRequest.isChunk, requestCoordinates]

theorem lin_outer (hx : c.Realized x P m) (hP : 1 < P) {i : ℕ} {r : MosaicRequest} (hr : (P1752.reqs c)[i]? = some r)
    (hc : r.isChunk = true) :
    P * lin c (outerForm c i) (keyScales c P (rawChartKey c x P m)) = (P865.outerAt x P m (P1752.reqs c) i : ℝ) := by
  rw [lin_key hx hP hr (chunk_key hc) (by simp)]
  simp [mosaicFirstValue, P865.outer_value hr hc, P865.outerAt, P865.pieceAt, hr]

theorem lin_sum {ι : Type} (S : Finset ι) (w : ι → Fin c.firsts → ℝ) (s : ChartScales) :
    lin c (∑ i ∈ S, w i) s = ∑ i ∈ S, lin c (w i) s := by
  simp only [lin, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

/-- P·lin of a sum of slices. -/
theorem lin_slices (hx : c.Realized x P m) (hP : 1 < P) (S : Finset ℕ)
    (hS : ∀ i ∈ S, ∃ r, (P1752.reqs c)[i]? = some r ∧ r.isChunk = true) :
    P * lin c (∑ i ∈ S, outerForm c i) (keyScales c P (rawChartKey c x P m)) =
      ((∑ i ∈ S, P865.outerAt x P m (P1752.reqs c) i : ℤ) : ℝ) := by
  rw [lin_sum, Finset.mul_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨r, hr, hc⟩ := hS i hi
  exact lin_outer hx hP hr hc

/-- A coordinate of a request which is not a piece of the caller a does not occur in the ledger of a. -/
theorem ledger_zero {a : S12.Address} {i : ℕ} {r : MosaicRequest} (hr : (P1752.reqs c)[i]? = some r)
    (ha : r.address ≠ a ∨ ∃ t u, r = .central t u) {K : S12.CoordinateKey}
    (hK : (r.isChunk = true ∧ K = .outer (chunkRank (P1752.reqs c) i)) ∨ ((∃ b ε, r = .bridge b ε) ∧ K = .bridge i))
    {n : Fin c.firsts} (hn : c.key.schema.first[n] = K) : ledgerForm c a n = 0 := by
  unfold ledgerForm
  rw [Finset.sum_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  cases hj : (P1752.reqs c)[j]? with
  | none => rfl
  | some q =>
    have hout : q.isChunk = true → q.address = a → (∀ t u, q ≠ .central t u) → outerForm c j n = 0 := by
      intro hq hqa hqc
      refine ite_eq_right fun h => ?_
      rw [hn] at h
      rcases hK with ⟨h1, rfl⟩ | ⟨-, rfl⟩
      · have : i = j := P881.rank_inj _ _ hr h1 hj hq (by injection h)
        subst this
        obtain rfl := Option.some.inj (hr.symm.trans hj)
        rcases ha with ha | ⟨t, u, h⟩
        · exact ha hqa
        · exact hqc t u h
      · cases h
    have hsw : ∀ k, keyForm c (.sweepLeft k) n = 0 ∧ keyForm c (.sweepRight k) n = 0 := by
      intro k
      constructor <;> refine ite_eq_right fun h => ?_ <;> rw [hn] at h <;>
        rcases hK with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> cases h
    cases q with
    | sweep b t u =>
      dsimp only
      split_ifs
      · rw [Pi.add_apply, (hsw _).1, (hsw _).2, add_zero]
      · rfl
    | bridge b ε =>
      dsimp only
      split_ifs with hb
      · rw [Pi.neg_apply, neg_eq_zero]
        refine ite_eq_right fun h => ?_
        rw [hn] at h
        rcases hK with ⟨-, rfl⟩ | ⟨-, rfl⟩
        · cases h
        · cases h
          obtain rfl := Option.some.inj (hr.symm.trans hj)
          rcases ha with ha | ⟨t, u, h⟩
          · exact ha hb
          · cases h
      · rfl
    | face b ε =>
      dsimp only
      split_ifs with hb
      · exact hout rfl hb (by simp)
      · rfl
    | chunk b ε t u =>
      dsimp only
      split_ifs with hb
      · exact hout rfl hb (by simp)
      · rfl
    | _ => rfl

/-- A sum of slices, one of which is not a piece of a, has a coefficient outside of the ledger of a. -/
theorem slices_free {a : S12.Address} (S : Finset ℕ) {i : ℕ} (hi : i ∈ S) {r : MosaicRequest}
    (hr : (P1752.reqs c)[i]? = some r) (hc : r.isChunk = true) (ha : r.address ≠ a ∨ ∃ t u, r = .central t u) :
    ∃ n, (∑ j ∈ S, outerForm c j) n ≠ 0 ∧ ledgerForm c a n = 0 := by
  obtain ⟨n, hlt, he⟩ := List.getElem_of_mem (P881.key_mem hr (chunk_key hc) (by simp))
  refine ⟨⟨n, hlt⟩, ?_, ledger_zero hr ha (.inl ⟨hc, rfl⟩) he⟩
  rw [Finset.sum_apply]
  have h0 : ∀ j ∈ S, 0 ≤ outerForm c j ⟨n, hlt⟩ := fun j _ => by
    simp only [keyForm]; split_ifs <;> norm_num
  have h1 : outerForm c i ⟨n, hlt⟩ = 1 := ite_eq_left he
  have := Finset.single_le_sum h0 hi
  rw [h1] at this
  linarith

/-- The two sides of one slice differ by at most P^(3/4). -/
theorem slice_typical (hc : c.Separable) (hx : c.Realized x P m) (hT : KeyTypical c P (rawChartKey c x P m)) {i : ℕ}
    {r : MosaicRequest} (hr : (P1752.reqs c)[i]? = some r) (hs : r.isChunk = true) :
    |(P865.innerAt x P m (P1752.reqs c) i : ℝ) - P865.outerAt x P m (P1752.reqs c) i| ≤ P ^ (3/4 : ℝ) := by
  have hlt : chunkRank (P1752.reqs c) i < c.key.schema.chunks :=
    (List.getElem?_eq_some_iff.mp (P865.filter_get MosaicRequest.isChunk _ hr hs)).1
  have h := hT.1 ⟨_, hlt⟩
  rw [P1189.key_discrepancy hc hx] at h
  have e : (chartCoordinates c.key x P m).e ⟨_, hlt⟩ =
      P865.innerAt x P m (P1752.reqs c) i - P865.outerAt x P m (P1752.reqs c) i := by
    change mosaicInner x P c.key.requests m ⟨_, hlt⟩ - mosaicOuter x P c.key.requests m ⟨_, hlt⟩ = _
    simp only [mosaicInner, mosaicOuter, P865.outer_value hr hs, P865.innerAt, P865.outerAt, P865.pieceAt, hr,
      Option.map_some, Option.getD_some]
  rw [e] at h
  exact_mod_cast h

theorem central_chunk {i : ℕ} (hi : i ∈ P865.centrals (P1752.reqs c)) :
    ∃ r, (P1752.reqs c)[i]? = some r ∧ r.isChunk = true ∧ ∃ t u, r = .central t u := by
  obtain ⟨t, u, h⟩ := P865.mem_centrals.1 hi
  exact ⟨_, h, rfl, t, u, rfl⟩

/-- The two roots. -/
theorem root_case (hc : c.Separable) (hx : H22.Whole c P m x) (hP : 1 < P) (hT : KeyTypical c P (rawChartKey c x P m))
    {a : S12.Address} (ha : a ∈ P1302.callers c) (h : a = [] ∨ a = [0]) :
    (∃ i, centralForm c i ≠ 0 ∧ ledgerForm c a i = 0) ∧
    |(P1598.perim x a 0 : ℝ) - P * lin c (centralForm c) (keyScales c P (rawChartKey c x P m))| ≤
      ((P1752.reqs c).length + 1) * P ^ (3/4 : ℝ) := by
  have A := P865.adm_of hx.1.1
  have hP0 : 0 ≤ P ^ (3/4 : ℝ) := by positivity
  obtain ⟨d, hd⟩ := P1920.caller_some hx ha
  obtain ⟨pair, hp⟩ := P1597.cut_exists A
  obtain ⟨j, hj, -⟩ := P865.central_full A hp ⟨0, (P865.central_panel hp).1⟩
  obtain ⟨r, hr, hr1, hr2⟩ := central_chunk hj
  refine ⟨slices_free _ hj hr hr1 (.inr hr2), ?_⟩
  have e1 : P * lin c (centralForm c) (keyScales c P (rawChartKey c x P m)) =
      ((∑ i ∈ P865.centrals (P1752.reqs c), P865.outerAt x P m (P1752.reqs c) i : ℤ) : ℝ) :=
    lin_slices hx.1 hP _ fun i hi => by
      obtain ⟨r, h1, h2, -⟩ := central_chunk hi
      exact ⟨r, h1, h2⟩
  obtain ⟨h1, h2⟩ := P865.central_lengths A hp
  obtain ⟨-, h3, h4, -⟩ := P874.central_split x hp
  have hd' := hd
  unfold mosaicCaller at hd'
  rw [hp] at hd'
  rw [e1]
  rcases h with rfl | rfl
  · have e2 : P1598.perim x [] 0 = palmBlue x := by
      have : d = freshCaller x.2.1 pair.1 true := (Option.some.inj hd').symm
      rw [← h3]; simp [P1598.perim, mosaicState, hd, this, freshCaller]
    rw [e2, h1]
    simp only [Int.cast_natCast, sub_self, abs_zero]
    positivity
  · have e2 : P1598.perim x [0] 0 = palmRed x := by
      have : d = freshCaller x.2.1 pair.2 true := (Option.some.inj hd').symm
      rw [← h4]; simp [P1598.perim, mosaicState, hd, this, freshCaller]
    have e3 : (P1598.perim x [0] 0 : ℝ) = ((∑ i ∈ P865.centrals (P1752.reqs c), P865.innerAt x P m (P1752.reqs c) i : ℤ) : ℝ) := by
      rw [h2, e2]; simp
    rw [e3, Int.cast_sum, Int.cast_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (P ^ (3/4 : ℝ)) fun i hi => ?_).trans ?_
    · obtain ⟨r, h1, h2, -⟩ := central_chunk hi
      exact slice_typical hc hx.1 hT h1 h2
    · rw [nsmul_eq_mul]
      have : (P865.centrals (P1752.reqs c)).card ≤ (P1752.reqs c).length :=
        (Finset.card_filter_le _ _).trans (Finset.card_range _).le
      have : ((P865.centrals (P1752.reqs c)).card : ℝ) ≤ (P1752.reqs c).length := by exact_mod_cast this
      nlinarith

/-- A child whose step is designated by the request number j. -/
theorem child_case (hx : H22.Whole c P m x) (hP : 1 < P) {J : S12.Address → ℕ} (hJ : Cuts c P m x J)
    {a : S12.Address} (ha : a ∈ P1302.callers c) (h1 : a ≠ []) (h2 : a ≠ [0]) :
    (∃ i, birthForm c J a i ≠ 0 ∧ ledgerForm c a i = 0) ∧
    |(P1598.perim x a 0 : ℝ) - P * lin c (birthForm c J a) (keyScales c P (rawChartKey c x P m))| ≤ P ^ (3/4 : ℝ) := by
  have A := P865.adm_of hx.1.1
  have hP0 : 0 ≤ P ^ (3/4 : ℝ) := by positivity
  obtain ⟨r, hr, hj, hadr, hstep⟩ := hJ a ha h1 h2
  have hne : r.address ≠ a := by
    rw [hadr]; intro h
    have := congrArg List.length h
    have := List.length_pos_of_ne_nil h1
    simp only [List.length_dropLast] at *; omega
  obtain ⟨d', l, e, h3, h4, h5, h6⟩ := P1920.child_some hx ha h1 h2
  have hl : l = P865.firstAt x P m (P1752.reqs c) (J a) := by
    rw [P865.firstAt_eq hr]; exact Option.some.inj (h4.symm.trans hstep)
  have he : (mosaicTrace x a.dropLast)[l]? = some e := by simpa [mosaicTrace, h3] using h5
  have hsize : P1598.perim x a 0 = e.child.filling.1 := by
    have : (detachedCaller x.2.1 d' e).disk = e.child := by
      unfold detachedCaller
      split
      · rfl
      · dsimp only; split_ifs <;> rfl
    simp [P1598.perim, mosaicState, h6, this]
  obtain ⟨-, e', hev, he'⟩ := P865.jump_step hr hj (A.valid _ r hr)
  rw [hadr, ← hl, he] at he'
  obtain rfl := Option.some.inj he'
  have hform : birthForm c J a = match (P1752.reqs c)[J a]? with
      | some (.bridge _ _) => keyForm c (.bridge (J a))
      | some (.face _ _) => outerForm c (J a)
      | some (.chunk _ _ _ _) => ∑ i ∈ P1752.ringOf (P1752.reqs c) (J a), outerForm c i
      | _ => 0 := ite_eq_right (by simp [h1, h2])
  rw [hr] at hform
  have hpm := P1752.piece_valid hx.1 hr
  have hbal : ∀ s runs, e.step = .face s runs → |(e.child.filling.1 : ℝ) - runs.length| ≤ P ^ (3/4 : ℝ) := by
    intro s runs hs
    have h7 := hx.2.1.1 _ hpm.2 e (by rw [hev]; exact List.mem_singleton_self _) s runs hs
    rwa [(P865.child_size he).2 s runs hs] at h7
  cases r with
  | bridge b ε =>
    dsimp only at hform
    rw [hform]
    have hk : S12.CoordinateKey.bridge (J a) ∈ requestCoordinates (P1752.reqs c) (J a) (.bridge b ε) := by
      simp [requestCoordinates]
    constructor
    · obtain ⟨n, hlt, hn⟩ := List.getElem_of_mem (P881.key_mem hr hk (by simp))
      exact ⟨⟨n, hlt⟩, by simp [keyForm, hn], ledger_zero hr (.inl hne) (.inr ⟨⟨b, ε, rfl⟩, rfl⟩) hn⟩
    · rw [lin_key hx.1 hP hr hk (by simp)]
      obtain ⟨s, j, hs⟩ : ∃ s j, e.step = .bridge s j := by
        obtain ⟨e2, s, j, hev2, hs, -⟩ := P865.bridge_kind (A.valid _ _ hr)
        rw [hev] at hev2
        obtain rfl : e = e2 := by simpa using hev2
        exact ⟨s, j, hs⟩
      have h9 : mosaicFirstValue x P c.key.requests m (.bridge (J a)) = j := P865.cutAt_eq hr hev hs
      rw [h9, hsize, ← (P865.child_size he).1 s j hs]
      simpa using hP0
  | face b ε =>
    dsimp only at hform
    rw [hform]
    obtain ⟨_, e2, _, s, runs, -, -, -, hev2, -, hs, -, -, -⟩ := P865.ring_read (r := .face b ε) rfl (A.valid _ _ hr)
    rw [hev] at hev2
    obtain rfl : e = e2 := by simpa using hev2
    refine ⟨by simpa using slices_free {J a} (Finset.mem_singleton_self _) hr rfl (.inl hne), ?_⟩
    rw [lin_outer hx.1 hP hr rfl, hsize]
    have : P865.outerAt x P m (P1752.reqs c) (J a) = runs.length := by
      rcases hj' : mosaicJump x b P ε true (m.2[J a]?.getD 0) with _ | ⟨n2, e3⟩
      · simp [readMosaicPiece, MosaicRequest.address, hj'] at hev
      · simp [readMosaicPiece, MosaicRequest.address, hj'] at hev
        simp [P865.outerAt, P865.pieceAt, hr, MosaicPiece.outerCount, readMosaicPiece, MosaicRequest.address, hj', hev, hs]
    rw [this]
    exact_mod_cast hbal s runs hs
  | chunk b ε t u =>
    dsimp only at hform
    rw [hform]
    have hL := hx.2.1.2.1
    obtain ⟨n, e2, s, runs, hj', hs, hlen, -, -⟩ := P1752.chunk_jump hx.1 hr
    have hee : e2 = e := by
      simp [readMosaicPiece, MosaicRequest.address, hj'] at hev
      exact hev
    subst hee
    refine ⟨slices_free _ ((P1752.mem_ringOf hx.1 hL hr rfl).2 ⟨_, hr, rfl, rfl⟩) hr rfl (.inl hne), ?_⟩
    have hR : ∀ i ∈ P1752.ringOf (P1752.reqs c) (J a), ∃ r, (P1752.reqs c)[i]? = some r ∧ P1752.isCut r = true :=
      fun i hi => P1752.ring_cut hi
    rw [lin_slices hx.1 hP _ fun i hi => (hR i hi).imp fun _ h => ⟨h.1, P1752.cut_chunk h.2⟩, hsize]
    have h7 := P1752.ring_length hx.1 hL hr rfl
    have h8 : ∑ i ∈ P1752.ringOf (P1752.reqs c) (J a), P865.outerAt x P m (P1752.reqs c) i = runs.length := by
      rw [← hlen, show (P1302.place (P1752.pieceOf c x P m (J a) (.chunk b ε t u))).2 = _ from h7, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      obtain ⟨r, h1, h2⟩ := hR i hi
      rw [P1752.outerOf_eq h1 h2]
      simp [P865.outerAt, P865.pieceAt, h1, MosaicPiece.outerCount]
    rw [h8]
    exact_mod_cast hbal s runs hs
  | _ => simp [MosaicRequest.isJump] at hj

/-- **Sizes at birth.** -/
theorem Gap7_of : CriticalFK.P1923.Gap7 := by
  intro c hc
  refine ⟨(P1752.reqs c).length + 1, fun P hP m x hx hT J hJ a ha => ?_⟩
  by_cases h : a = [] ∨ a = [0]
  · rw [show birthForm c J a = centralForm c from ite_eq_left h]
    exact root_case hc hx hP hT ha h
  · obtain ⟨h1, h2⟩ := not_or.1 h
    obtain ⟨h3, h4⟩ := child_case hx hP hJ ha h1 h2
    refine ⟨h3, h4.trans (le_mul_of_one_le_left (by positivity) ?_)⟩
    have : (0 : ℝ) ≤ (P1752.reqs c).length := Nat.cast_nonneg _
    linarith

#print axioms Gap7_of
end CriticalFK.P1961
