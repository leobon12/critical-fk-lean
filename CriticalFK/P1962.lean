import CriticalFK.P1958
import CriticalFK.P1960Defs
import CriticalFK.P1598Walk

/-! P1962: `P1923.Gap8`, the ledger of one caller. The perimeter at the terminal is the perimeter at the birth plus the recorded side
changes of all sweeps and the recorded sizes of all designated jumps; each step of a designated jump costs 2 more. -/
noncomputable section
open Set
open scoped Classical BigOperators
namespace CriticalFK.P1962
open I01 P1923

variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks} {a : S12.Address}

/-- The chart stops at the terminal: the children leave at designated jumps, and these lie before the terminal. -/
theorem stop_eq (hc : c.Separable) (hP : 1 < P) (H : H22.Whole c P m x) {j t}
    (hj : (P1752.reqs c)[j]? = some (.terminal a t)) :
    P1302.stopStep c x P m a = (P1752.pieceOf c x P m j (.terminal a t)).first := by
  have A := P865.adm_of H.1.1
  -- all pieces of the caller end before the terminal
  have key : ∀ i r, (P1752.reqs c)[i]? = some r → r.address = a →
      (P1752.pieceOf c x P m i r).last ≤ (P1752.pieceOf c x P m j (.terminal a t)).first := by
    intro i r hi ha
    by_cases hij : i = j
    · subst hij
      obtain rfl := Option.some.inj (hi.symm.trans hj)
      exact le_rfl
    have hs := A.separate i _ j _ hi hj hij
    unfold MosaicPiece.Separate at hs
    rw [P865.request_eq, P865.request_eq] at hs
    cases r with
    | fresh b => exact Nat.zero_le _
    | central t u => exact Nat.zero_le _
    | terminal b t' => exact absurd ha hs
    | sweep | bridge | face | chunk => exact hs ha
  refine le_antisymm (P1597.foldr_max_le fun k hk => ?_) ?_
  · rcases List.mem_append.mp hk with h | h
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
      obtain ⟨hp, ha⟩ := List.mem_filter.mp hp
      rw [decide_eq_true_eq] at ha
      obtain ⟨i, hi, he⟩ := P1302.piece_read hp
      rw [he]
      exact key i _ hi ha
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp h
      obtain ⟨b, hb, hl⟩ := List.mem_filterMap.mp hl
      split_ifs at hl with h0
      obtain ⟨h1, h2, h3⟩ := h0
      obtain ⟨J, hJ⟩ := P1958.Gap4_of c hc P hP m x H
      obtain ⟨r, hr, hr', hra, hst⟩ := hJ b hb h1 h2
      rw [hst] at hl
      obtain ⟨_, -, h4, -⟩ := P1960.jump_get H.1 hr hr'
      have := key _ r hr (hra.trans h3)
      rw [← Option.some.inj hl, ← h4]
      exact this
  · have h := P1302.last_le_stop (c := c) (P1752.piece_valid H.1 hj).2
    rw [P865.request_eq] at h
    exact h

/-- Change of the perimeter at one step. -/
theorem perim_step {l : ℕ} {e} (he : (mosaicTrace x a)[l]? = some e) :
    (P1598.perim x a (l+1) : ℤ) - P1598.perim x a l = match e.step with
      | .bridge _ j => -(j : ℤ) - 2
      | .face _ runs => (runs.length : ℤ) - 2 := by
  obtain ⟨h1, h2, -⟩ := P1598.trace_step he e.child.filling
  rw [h2]
  cases hs : e.step with
  | bridge s j => simp only [hs, P1598.Fit, P1598.nx] at h1 ⊢; omega
  | face s runs => simp only [hs, P1598.Fit, P1598.nx] at h1 ⊢; omega

theorem perim_len (h0 : 0 < (mosaicTrace x a).length) {l : ℕ} (hl : l ≤ (mosaicTrace x a).length) :
    (P1598.perim x a l : ℤ) = P865.len x a l + 2 := by
  obtain ⟨z, hz, hv⟩ : ∃ z, mosaicState x a l = some z ∧ z.Valid := by
    rcases Nat.lt_or_ge l (mosaicTrace x a).length with h | h
    · have he := List.getElem?_eq_getElem h
      obtain ⟨d, hd⟩ := P1118.caller_of_trace he
      obtain ⟨z, hz, hv, -⟩ := P872.step_data hd he
      exact ⟨z, hz, hv.1⟩
    · obtain ⟨n, hn⟩ : ∃ n, l = n + 1 := ⟨l - 1, by omega⟩
      subst hn
      have he := List.getElem?_eq_getElem (show n < (mosaicTrace x a).length by omega)
      obtain ⟨d, hd⟩ := P1118.caller_of_trace he
      obtain ⟨_, -, hv, -, -, hz⟩ := P872.step_data hd he
      exact ⟨_, hz, hv.2.1⟩
  rw [P1598.perim_eq hz, P656.valid_perimeter hv]
  simp only [P865.len, hz, Option.map_some, Option.getD_some, S08.SideLengths.perimeter]
  push_cast; ring

/-- Requests of the caller a for sweeps and for jumps. -/
def Sw (c : FiniteChartCode) (a : S12.Address) : Finset ℕ :=
  (Finset.range (P1752.reqs c).length).filter fun i => ∃ t u, (P1752.reqs c)[i]? = some (.sweep a t u)
def Jm (c : FiniteChartCode) (a : S12.Address) : Finset ℕ :=
  (Finset.range (P1752.reqs c).length).filter fun i => ∃ r, (P1752.reqs c)[i]? = some r ∧ r.isJump = true ∧ r.address = a

theorem mem_Sw {i : ℕ} : i ∈ Sw c a ↔ ∃ t u, (P1752.reqs c)[i]? = some (.sweep a t u) := by
  refine ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2 ⟨?_, h⟩⟩
  obtain ⟨_, _, h⟩ := h
  exact Finset.mem_range.2 (List.getElem?_eq_some_iff.1 h).1
theorem mem_Jm {i : ℕ} : i ∈ Jm c a ↔ ∃ r, (P1752.reqs c)[i]? = some r ∧ r.isJump = true ∧ r.address = a := by
  refine ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2 ⟨?_, h⟩⟩
  obtain ⟨_, h, -⟩ := h
  exact Finset.mem_range.2 (List.getElem?_eq_some_iff.1 h).1

abbrev fs (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (i : ℕ) : ℕ := P865.firstAt x P m (P1752.reqs c) i
def ls (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (i : ℕ) : ℕ :=
  ((P865.pieceAt x P m (P1752.reqs c) i).map (·.last)).getD 0

theorem ls_eq {i r} (h : (P1752.reqs c)[i]? = some r) : ls c x P m i = (P1752.pieceOf c x P m i r).last := by
  simp [ls, P865.pieceAt, h]

/-- What a designated jump records. -/
def w (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (i : ℕ) : ℤ :=
  if ((P1752.reqs c)[i]?.map P865.isBridge).getD false then - P865.cutAt x P m c.key.requests i
  else P865.outerAt x P m (P1752.reqs c) i

/-- **One designated step**: the requests at this step record the change of the perimeter up to 2. -/
theorem jump_sum (H : H22.Whole c P m x) (hA : Apart c P m x) {i₀ : ℕ} (h0 : i₀ ∈ Jm c a) :
    (P1598.perim x a (fs c x P m i₀ + 1) : ℤ) - P1598.perim x a (fs c x P m i₀) =
      -2 + ∑ i ∈ (Jm c a).filter (fun i => fs c x P m i = fs c x P m i₀), w c x P m i := by
  have A := P865.adm_of H.1.1
  obtain ⟨r₀, hr, hj, rfl⟩ := mem_Jm.1 h0
  obtain ⟨e, hev, -, he, hk⟩ := P1960.jump_get H.1 hr hj
  have he' : (mosaicTrace x r₀.address)[fs c x P m i₀]? = some e := by rw [fs, P865.firstAt_eq hr]; exact he
  rw [perim_step he']
  -- a request at the same step has the same kind
  have same : ∀ i r, (P1752.reqs c)[i]? = some r → r.isJump = true → r.address = r₀.address →
      fs c x P m i = fs c x P m i₀ → isUp r = isUp r₀ := by
    intro i r hi hr' ha hf
    obtain ⟨e', -, -, h2, h3⟩ := P1960.jump_get H.1 hi hr'
    rw [ha, ← P865.firstAt_eq hi, show P865.firstAt x P m (P1752.reqs c) i = _ from hf, he'] at h2
    obtain rfl := Option.some.inj h2
    cases hu : isUp r <;> cases hu' : isUp r₀ <;> simp only [hu, hu', ite_true, ite_false, Bool.false_eq_true] at h3 hk ⊢
    · obtain ⟨s, k, h3⟩ := h3; obtain ⟨s', k', hk⟩ := hk; rw [hk] at h3; cases h3
    · obtain ⟨s, k, h3⟩ := h3; obtain ⟨s', k', hk⟩ := hk; rw [hk] at h3; cases h3
  cases hu : isUp r₀ with
  | false =>
    obtain ⟨s, k, hs⟩ : ∃ s k, e.step = .bridge s k := by simpa [hu] using hk
    obtain ⟨b, ε, rfl⟩ : ∃ b ε, r₀ = .bridge b ε := by
      cases r₀ <;> simp_all [isUp]
    have hf : (Jm c b).filter (fun i => fs c x P m i = fs c x P m i₀) = {i₀} := by
      ext i
      rw [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hm, hf⟩
        obtain ⟨r, hi, h1, h2⟩ := mem_Jm.1 hm
        have h3 := same i r hi h1 h2 hf
        obtain ⟨b', ε', rfl⟩ : ∃ b' ε', r = .bridge b' ε' := by
          cases r <;> simp_all [isUp]
        obtain rfl : b' = b := h2
        by_contra hne
        refine hA i i₀ b' ε' ε hi hr hne ?_
        rw [fs, fs, P865.firstAt_eq hi, P865.firstAt_eq hr] at hf
        exact hf
      · rintro rfl; exact ⟨h0, rfl⟩
    change _ = -2 + ∑ i ∈ (Jm c b).filter _, _
    rw [hf, Finset.sum_singleton]
    simp only [w, hr, Option.map_some, Option.getD_some, P865.isBridge, ite_true, hs]
    rw [P865.cutAt_eq hr hev hs]; ring
  | true =>
    obtain ⟨s, runs, hs⟩ : ∃ s runs, e.step = .face s runs := by simpa [hu] using hk
    have ring_of : ∀ r : MosaicRequest, r.isJump = true → isUp r = true → P865.isRing r = true := by
      intro r h1 h2
      cases r <;> simp_all [isUp, P865.isRing, MosaicRequest.isJump]
    have hf : (Jm c r₀.address).filter (fun i => fs c x P m i = fs c x P m i₀) =
        (P865.rings (P1752.reqs c) r₀.address).filter
          fun i => P865.firstAt x P m (P1752.reqs c) i = P865.firstAt x P m (P1752.reqs c) i₀ := by
      ext i
      rw [Finset.mem_filter, Finset.mem_filter, P865.mem_rings, mem_Jm]
      constructor
      · rintro ⟨⟨r, hi, h1, h2⟩, hf⟩
        exact ⟨⟨r, hi, ring_of r h1 ((same i r hi h1 h2 hf).trans hu), h2⟩, hf⟩
      · rintro ⟨⟨r, hi, h1, h2⟩, hf⟩
        exact ⟨⟨r, hi, (P865.ring_jump h1).1, h2⟩, hf⟩
    rw [hf]
    have h1 := (P865.ring_lengths A (P865.mem_rings.2 ⟨r₀, hr, ring_of _ hj hu, rfl⟩) he' hs).1
    have h2 : ∀ i ∈ (P865.rings (P1752.reqs c) r₀.address).filter
        (fun i => P865.firstAt x P m (P1752.reqs c) i = P865.firstAt x P m (P1752.reqs c) i₀),
        w c x P m i = P865.outerAt x P m (P1752.reqs c) i := by
      intro i hi
      obtain ⟨r, hi, h1, -⟩ := P865.mem_rings.1 (Finset.mem_filter.1 hi).1
      have : P865.isBridge r = false := by cases r <;> simp_all [P865.isRing, P865.isBridge]
      simp [w, hi, this]
    rw [Finset.sum_congr rfl h2, h1]
    simp only [hs]; ring

/-- A sweep. -/
theorem sweep_sum (H : H22.Whole c P m x) {i : ℕ} (hi : i ∈ Sw c a) :
    ∑ l ∈ Finset.Ico (fs c x P m i) (ls c x P m i), ((P1598.perim x a (l+1) : ℤ) - P1598.perim x a l) =
      P865.sweepAt x P m (P1752.reqs c) i := by
  obtain ⟨t, u, hi⟩ := mem_Sw.1 hi
  obtain ⟨h1, -, h2⟩ := P1302.sweep_facts H.1.1 (P1752.piece_valid H.1 hi).2 (by rw [P865.request_eq]; rfl)
  rw [P865.request_eq] at h2
  change _ ≤ (mosaicTrace x a).length at h2
  rw [Finset.sum_Ico_eq_sub _ (by rw [fs, P865.firstAt_eq hi, ls_eq hi]; exact h1.le),
    Finset.sum_range_sub (fun l => (P1598.perim x a l : ℤ)), Finset.sum_range_sub (fun l => (P1598.perim x a l : ℤ)),
    P865.sweepAt_eq hi, fs, P865.firstAt_eq hi, ls_eq hi, perim_len (by omega) h2, perim_len (by omega) (h1.le.trans h2)]
  change _ = P865.len x a (P1752.pieceOf c x P m i (.sweep a t u)).last - P865.len x a (P1752.pieceOf c x P m i (.sweep a t u)).first
  ring

/-- **The form reads what the pieces record.** -/
theorem form_key (hP : 1 < P) (H : H22.Whole c P m x) (a : S12.Address) :
    P * lin c (ledgerForm c a) (keyScales c P (rawChartKey c x P m)) =
      ((∑ i ∈ Sw c a, P865.sweepAt x P m (P1752.reqs c) i + ∑ i ∈ Jm c a, w c x P m i : ℤ) : ℝ) := by
  have hP0 : P ≠ 0 := by positivity
  rw [Sw, Jm, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib, ledgerForm, P1960.lin_sum, Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨r, hr⟩ : ∃ r, (P1752.reqs c)[i]? = some r := ⟨_, List.getElem?_eq_getElem (Finset.mem_range.1 hi)⟩
  have ring : r.isJump = true → r.isChunk = true →
      P * lin c (outerForm c i) (keyScales c P (rawChartKey c x P m)) = (w c x P m i : ℝ) := by
    intro h1 h2
    rw [P1960.lin_outer H.1 hr h2, mul_div_cancel₀ _ hP0]
    have : P865.isBridge r = false := by cases r <;> simp_all [MosaicRequest.isChunk, P865.isBridge]
    simp [w, hr, this, P865.outerAt, P865.pieceAt]
  cases r with
  | sweep b t u =>
    simp only [hr, Option.some.injEq, MosaicRequest.sweep.injEq]
    by_cases hb : b = a
    · subst hb
      simp only [ite_true, true_and, exists_eq_left', MosaicRequest.isJump, Bool.false_eq_true, false_and, ite_false, add_zero]
      rw [lin_add, P1960.lin_key H.1 (P881.key_mem hr (by simp [requestCoordinates]) (by simp)) (by simp),
        P1960.lin_key H.1 (P881.key_mem hr (by simp [requestCoordinates]) (by simp)) (by simp), ← add_div, mul_div_cancel₀ _ hP0]
      simp [mosaicFirstValue, P865.sweep_value (x := x) (P := P) (m := m) hr rfl, P865.sweepAt, P865.pieceAt, hr]
    · simp [hb, MosaicRequest.isJump, lin_zero]
  | bridge b ε =>
    by_cases hb : b = a
    · subst hb
      have h1 : lin c (-keyForm c (.bridge i)) (keyScales c P (rawChartKey c x P m)) =
          -(P865.cutAt x P m c.key.requests i / P) := by
        rw [← zero_sub, P1960.lin_sub, lin_zero, P1960.lin_key H.1 (P1960.bridge_mem hr) (by simp), zero_sub]; rfl
      simp only [hr, ite_true, h1]
      simp [MosaicRequest.isJump, MosaicRequest.address, w, hr, P865.isBridge]
      field_simp
    · simp [hr, hb, MosaicRequest.isJump, MosaicRequest.address, lin_zero]
  | face b ε =>
    by_cases hb : b = a
    · subst hb
      simp only [hr, ite_true, ring rfl rfl]
      simp [MosaicRequest.isJump, MosaicRequest.address]
    · simp [hr, hb, MosaicRequest.isJump, MosaicRequest.address, lin_zero]
  | chunk b ε t u =>
    by_cases hb : b = a
    · subst hb
      simp only [hr, ite_true, ring rfl rfl]
      simp [MosaicRequest.isJump, MosaicRequest.address]
    · simp [hr, hb, MosaicRequest.isJump, MosaicRequest.address, lin_zero]
  | _ => simp [hr, MosaicRequest.isJump, lin_zero]

/-- **The ledger**: up to 2 for each designated step. -/
theorem ledger (H : H22.Whole c P m x) (hA : Apart c P m x) {j t} (hj : (P1752.reqs c)[j]? = some (.terminal a t)) :
    (P1598.perim x a (P1752.pieceOf c x P m j (.terminal a t)).first : ℤ) - P1598.perim x a 0 =
      ∑ i ∈ Sw c a, P865.sweepAt x P m (P1752.reqs c) i + ∑ i ∈ Jm c a, w c x P m i -
        2 * ((Jm c a).image (fs c x P m)).card := by
  have A := P865.adm_of H.1.1
  set T := (P1752.pieceOf c x P m j (.terminal a t)).first with hT
  have before : ∀ i r, (P1752.reqs c)[i]? = some r → r.address = a → (r.isSweep = true ∨ r.isJump = true) →
      (P1752.pieceOf c x P m i r).last ≤ T := by
    intro i r hi ha hk
    have hij : i ≠ j := by
      rintro rfl
      obtain rfl := Option.some.inj (hi.symm.trans hj)
      simp [MosaicRequest.isSweep, MosaicRequest.isJump] at hk
    have hs := A.separate i _ j _ hi hj hij
    unfold MosaicPiece.Separate at hs
    rw [P865.request_eq, P865.request_eq] at hs
    cases r <;> simp [MosaicRequest.isSweep, MosaicRequest.isJump] at hk <;> exact hs ha
  have sweep_apart : ∀ i ∈ Sw c a, ∀ i' r, (P1752.reqs c)[i']? = some r → r.address = a → (r.isSweep = true ∨ r.isJump = true) →
      i ≠ i' → ls c x P m i ≤ fs c x P m i' ∨ (P1752.pieceOf c x P m i' r).last ≤ fs c x P m i := by
    intro i hi i' r hr ha hk hne
    obtain ⟨t, u, hi⟩ := mem_Sw.1 hi
    have hs := A.separate i _ i' _ hi hr hne
    unfold MosaicPiece.Separate at hs
    rw [P865.request_eq, P865.request_eq] at hs
    rw [ls_eq hi, fs, fs, P865.firstAt_eq hi, P865.firstAt_eq hr]
    cases r <;> simp [MosaicRequest.isSweep, MosaicRequest.isJump] at hk <;>
      simpa [MosaicRequest.address, MosaicRequest.isJump] using hs ha.symm
  have hun : Finset.range T = (Sw c a).biUnion (fun i => Finset.Ico (fs c x P m i) (ls c x P m i)) ∪ (Jm c a).image (fs c x P m) := by
    ext l
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_image]
    constructor
    · intro hl
      obtain ⟨i, r, hi, ha, hk, h1, h2⟩ := P1958.covered H.1 H.2.1.2.2.1 T j _ hj rfl hl
      change r.address = a at ha
      rcases hk with hk | hk
      · left
        cases r with
        | sweep b t u =>
          obtain rfl : b = a := ha
          exact ⟨i, mem_Sw.2 ⟨t, u, hi⟩, by rw [fs, P865.firstAt_eq hi]; exact h1, by rw [ls_eq hi]; exact h2⟩
        | _ => cases hk
      · right
        obtain ⟨_, -, h3, -⟩ := P1960.jump_get H.1 hi hk
        exact ⟨i, mem_Jm.2 ⟨r, hi, hk, ha⟩, (P865.firstAt_eq hi).trans (by change (P1752.pieceOf c x P m i r).first = l; omega)⟩
    · rintro (⟨i, hi, h1, h2⟩ | ⟨i, hi, rfl⟩)
      · obtain ⟨t, u, hi⟩ := mem_Sw.1 hi
        rw [ls_eq hi] at h2
        exact h2.trans_le (before i _ hi rfl (.inl rfl))
      · obtain ⟨r, hi, hk, ha⟩ := mem_Jm.1 hi
        obtain ⟨_, -, h3, -⟩ := P1960.jump_get H.1 hi hk
        have := before i r hi ha (.inr hk)
        have h4 : fs c x P m i = (P1752.pieceOf c x P m i r).first := P865.firstAt_eq hi
        omega
  have hdis : Disjoint ((Sw c a).biUnion fun i => Finset.Ico (fs c x P m i) (ls c x P m i)) ((Jm c a).image (fs c x P m)) := by
    rw [Finset.disjoint_left]
    intro l h1 h2
    obtain ⟨i, hi, h1⟩ := Finset.mem_biUnion.1 h1
    obtain ⟨i', hi', rfl⟩ := Finset.mem_image.1 h2
    rw [Finset.mem_Ico] at h1
    obtain ⟨r, hr, hk, ha⟩ := mem_Jm.1 hi'
    have hne : i ≠ i' := by
      rintro rfl
      obtain ⟨t, u, hi⟩ := mem_Sw.1 hi
      obtain rfl := Option.some.inj (hi.symm.trans hr)
      cases hk
    obtain ⟨_, -, h3, -⟩ := P1960.jump_get H.1 hr hk
    have h4 := sweep_apart i hi i' r hr ha (.inr hk) hne
    have h5 : fs c x P m i' = (P1752.pieceOf c x P m i' r).first := P865.firstAt_eq hr
    omega
  have hpair : ((Sw c a : Finset ℕ) : Set ℕ).PairwiseDisjoint fun i => Finset.Ico (fs c x P m i) (ls c x P m i) := by
    intro i hi i' hi' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro l h1 h2
    rw [Finset.mem_Ico] at h1 h2
    obtain ⟨t, u, hr⟩ := mem_Sw.1 (Finset.mem_coe.1 hi')
    have h4 := sweep_apart i (Finset.mem_coe.1 hi) i' _ hr rfl (.inl rfl) hne
    rw [← ls_eq hr] at h4
    omega
  rw [← Finset.sum_range_sub (fun l => (P1598.perim x a l : ℤ)) T, hun, Finset.sum_union hdis, Finset.sum_biUnion hpair,
    Finset.sum_congr rfl fun i hi => sweep_sum H hi]
  have hJ : ∀ l ∈ (Jm c a).image (fs c x P m), (P1598.perim x a (l+1) : ℤ) - P1598.perim x a l =
      -2 + ∑ i ∈ (Jm c a).filter (fun i => fs c x P m i = l), w c x P m i := by
    intro l hl
    obtain ⟨i₀, h0, rfl⟩ := Finset.mem_image.1 hl
    exact jump_sum H hA h0
  rw [Finset.sum_congr rfl hJ, Finset.sum_add_distrib,
    Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem _ hi), Finset.sum_const, nsmul_eq_mul]
  ring

/-- `P1923.Gap8`. -/
theorem Gap8_of : CriticalFK.P1923.Gap8 := by
  intro c hc
  refine ⟨2 * (P1752.reqs c).length, fun P hP m x H hA a ha => ?_⟩
  obtain ⟨t, ht⟩ := H.2.2.1.1 a ha
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 ht
  have hj : (P1752.reqs c)[j]? = some (.terminal a t) := hj
  have A := P865.adm_of H.1.1
  obtain ⟨d, hd, -⟩ := A.darts hj
  refine ⟨by rw [hd]; rfl, ?_⟩
  have hle : (P1752.pieceOf c x P m j (.terminal a t)).first ≤ (mosaicTrace x a).length := by
    obtain ⟨z, hz, -⟩ := A.alive j a t hj
    have hz : mosaicState x a (P1752.pieceOf c x P m j (.terminal a t)).first = some z := hz
    by_contra h
    rw [P874.requestState_eq hd, P874.stateAt, ite_eq_right (by omega), List.getElem?_eq_none (by omega)] at hz
    cases hz
  rw [lastPerim, stop_eq hc hP H hj, min_eq_left hle, form_key hP H a]
  have h := congrArg (Int.cast (R := ℝ)) (ledger H hA hj)
  have hcard : ((Jm c a).image (fs c x P m)).card ≤ (P1752.reqs c).length :=
    Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (Finset.card_range _).le)
  have hcard : (((Jm c a).image (fs c x P m)).card : ℝ) ≤ (P1752.reqs c).length := by exact_mod_cast hcard
  push_cast at h ⊢
  rw [h, sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
  linarith

end CriticalFK.P1962

#print axioms CriticalFK.P1962.Gap8_of
