import CriticalFK.P1594Words
import CriticalFK.P1594Ratio
import CriticalFK.P1664Rules
import CriticalFK.P1302Rings
import CriticalFK.P1560Children

/-! P1594: a bad ring slice of a designated face, or a sweep which cuts off no boundary, is an event on the
word of the caller; its probability is small for the peeling with any side lengths. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1594
open F14 S08 S48 I01 P1664

/-- The `r`-th large ring of the word has sizes of order `P` and a bad slice. -/
def JumpSet (K X P : ℝ) (r : ℕ) (cut : ℝ) (lo hi : ℕ → ℕ) : Set (List Step) :=
  {w | ∃ j st, jumpRule (cut * P) true r w = some j ∧ w[j]? = some st ∧ BadStep K X P lo hi st ∧
    big (cut * P) true (some st) = true}

theorem jumpSet_le {K cut : ℝ} (hK : 1 ≤ K) (hc : 0 < cut) {δ : ℝ} (hδ : 0 < δ) : ∃ X₀ P₀ : ℝ, 0 < X₀ ∧
    ∀ P ≥ P₀, ∀ X ≥ X₀, ∀ (r : ℕ) (lo hi : ℕ → ℕ), (∀ n, lo n ≤ hi n ∧ hi n ≤ n) → ∀ b,
      peelingSequenceLaw b {s | stopWord s ∈ JumpSet K X P r cut lo hi} ≤ ENNReal.ofReal δ := by
  obtain ⟨A, P₀, hA, -, h⟩ := bad_le hK hc
  have hs : 0 < Real.sqrt (A / δ) := Real.sqrt_pos.2 (by positivity)
  refine ⟨Real.sqrt (A / δ), P₀, hs, fun P hP X hX r lo hi hl b => ?_⟩
  have hX0 : 0 < X := hs.trans_le hX
  refine bad_jump (Bad := {a | BadStep K X P lo hi a ∧ big (cut * P) true (some a) = true}) (cut * P) true
    (fun a ha => ha.2) (fun b => ?_) r b (B := JumpSet K X P r cut lo hi) fun w hw => ?_
  · refine le_trans (ENNReal.tsum_le_tsum fun a => ?_) ((h P hP X hX0 lo hi hl b).trans ?_)
    · by_cases ha : BadStep K X P lo hi a
      · rw [ite_eq_left ha]; split_ifs
        · exact le_rfl
        · exact zero_le
      · rw [ite_eq_right fun h : a ∈ {a | _} => ha h.1]; exact zero_le
    · gcongr
      rw [div_le_iff₀ (by positivity), ← div_le_iff₀' hδ]
      calc A / δ = Real.sqrt (A / δ) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ ≤ X ^ 2 := by gcongr
  · obtain ⟨j, st, h1, h2, h3, h4⟩ := hw
    exact ⟨j, st, h1, h2, h3, h4⟩

theorem jumpSet_nil (K X P r cut lo hi) : ([] : List Step) ∉ JumpSet K X P r cut lo hi := by
  rintro ⟨j, st, -, h, -⟩; simp at h

/-- The ends of the slice of a request, as functions of the length of the ring. -/
def sliceOf (m : MosaicMarks) : MosaicRequest → (ℕ → ℕ) × (ℕ → ℕ)
  | .chunk _ _ t u => (fun n => ⌊(n : ℝ) * mosaicTime m t⌋₊, fun n => ⌊(n : ℝ) * mosaicTime m u⌋₊)
  | .central t u => (fun n => ⌊(n : ℝ) * mosaicTime m t⌋₊, fun n => ⌊(n : ℝ) * mosaicTime m u⌋₊)
  | _ => (fun _ => 0, fun n => n)

theorem floors_ok {s t : ℝ} (_ : 0 ≤ s) (ht : t ≤ 1) {n₀ : ℕ} (h : ⌊(n₀ : ℝ) * s⌋₊ < ⌊(n₀ : ℝ) * t⌋₊) (n : ℕ) :
    ⌊(n : ℝ) * s⌋₊ ≤ ⌊(n : ℝ) * t⌋₊ ∧ ⌊(n : ℝ) * t⌋₊ ≤ n := by
  have hst : s ≤ t := by
    by_contra h1
    push Not at h1
    exact absurd h (not_lt.2 (Nat.floor_mono (by gcongr)))
  refine ⟨Nat.floor_mono (by gcongr), ?_⟩
  calc ⌊(n : ℝ) * t⌋₊ ≤ ⌊(n : ℝ)⌋₊ := Nat.floor_mono (mul_le_of_le_one_right (Nat.cast_nonneg n) ht)
    _ = n := Nat.floor_natCast n

variable {x : PalmSample} {P : ℝ} {m : MosaicMarks}

theorem word_get {a : S12.Address} {i : ℕ} : (word x a)[i]? = ((mosaicTrace x a)[i]?).map (·.step) := by
  simp [word]

theorem trace_child {a : S12.Address} {e} (h : e ∈ mosaicTrace x a) : e.step.child = e.child.filling.1 := by
  unfold mosaicTrace at h
  cases hc : mosaicCaller x a with
  | none => simp [hc] at h
  | some c =>
    rw [hc] at h
    exact P1560.event_of (c := c) h

theorem jump_core {a : S12.Address} {cut : ℚ} {r n : ℕ} {e : PeelEvent (ST1.representative x.2.1.1.1)}
    (h : mosaicJump x a P cut true r = some (n, e)) : ∃ s runs, e.step = .face s runs ∧
      jumpRule (cut * P) true r (word x a) = some n ∧ (word x a)[n]? = some e.step ∧
      big (cut * P) true (some e.step) = true ∧ e.child.filling.1 = runs.sum := by
  simp only [mosaicJump, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨i, hi, e', he, rfl, rfl⟩ := h
  rw [mosaicJumps_eq] at hi
  have h1 : (word x a)[i]? = some e'.step := by rw [word_get, he]; rfl
  have h2 := (List.mem_filter.1 (List.mem_of_getElem? hi)).2
  rw [h1] at h2
  have h3 := trace_child (List.mem_of_getElem? he)
  cases hs : e'.step with
  | bridge s j => rw [hs] at h2; simp [big] at h2
  | face s runs =>
    rw [hs] at h1 h2 h3
    exact ⟨s, runs, rfl, hi, h1, h2, h3.symm⟩

theorem piece_bad {p : MosaicPiece x} (hj : p.request.isJump = true) (hc : p.request.isChunk = true)
    {e : PeelEvent (ST1.representative x.2.1.1.1)} (he : p.events = [e]) {s : Side} {runs : List ℕ}
    (hs : e.step = .face s runs) (hr : e.child.filling.1 = runs.sum) {lo hi : ℕ → ℕ}
    (h1 : p.outerStart = lo runs.length) (h2 : p.outerStop = hi runs.length) {K X : ℝ}
    (hsz : ∀ n ∈ P1302.pieceSizes p, P / K ≤ (n : ℝ) ∧ (n : ℝ) ≤ K * P)
    (hbad : X * Real.sqrt P < |(p.innerCount : ℝ) - (p.outerCount : ℝ)|) : BadStep K X P lo hi e.step := by
  have h3 : ∀ n ∈ [e.child.filling.1, runs.length], n ∈ P1302.pieceSizes p := by
    intro n hn
    unfold P1302.pieceSizes
    rw [ite_eq_left hj, he]
    refine List.mem_append_right _ ?_
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hs]
    exact hn
  have h4 := hsz e.child.filling.1 (h3 _ (by simp))
  have h5 := hsz runs.length (h3 _ (by simp))
  rw [hr] at h4
  have h6 : p.innerCount = ((runs.drop p.outerStart).take p.outerCount).sum := by
    unfold MosaicPiece.innerCount
    cases hq : p.request <;> rw [hq] at hj hc <;> simp [MosaicRequest.isJump, MosaicRequest.isChunk] at hj hc
    all_goals simp [he, hs]
  rw [hs]
  refine ⟨h5.2, h5.1, h4.1, ?_⟩
  rw [h6] at hbad
  unfold MosaicPiece.outerCount at hbad
  rw [h1, h2] at hbad
  exact hbad

/-- A bad slice of a designated ring. -/
theorem jump_word {h : ℕ} (hx : finiteMosaicAdmissible x P h m) {i : ℕ} {q : MosaicRequest} {a : S12.Address}
    {cut : ℚ} (hq : q = .face a cut ∨ ∃ t u, q = .chunk a cut t u) {K X : ℝ}
    (hp : readMosaicPiece x P (mosaicRequests h) m i q ∈ finiteMosaicPieces x P h m)
    (hsz : ∀ n ∈ P1302.pieceSizes (readMosaicPiece x P (mosaicRequests h) m i q), P / K ≤ (n : ℝ) ∧ (n : ℝ) ≤ K * P)
    (hbad : X * Real.sqrt P < |((readMosaicPiece x P (mosaicRequests h) m i q).innerCount : ℝ) -
      ((readMosaicPiece x P (mosaicRequests h) m i q).outerCount : ℝ)|) :
    (0 < cut ∧ ∀ n, (sliceOf m q).1 n ≤ (sliceOf m q).2 n ∧ (sliceOf m q).2 n ≤ n) ∧
      word x a ∈ JumpSet K X P (m.2[i]?.getD 0) cut (sliceOf m q).1 (sliceOf m q).2 := by
  have hv := hx.2.1 _ hp
  rcases hq with rfl | ⟨t, u, rfl⟩
  · rcases hj : mosaicJump x a P cut true (m.2[i]?.getD 0) with _ | ⟨n, e⟩
    · have := hv.2.1
      simp [readMosaicPiece, MosaicRequest.address, hj] at this
    · obtain ⟨s, runs, h1, h2, h3, h4, h5⟩ := jump_core hj
      have hcut : 0 < cut := by
        have h6 := hv.2.2.2
        rw [P562.readMosaicPiece_request] at h6
        exact h6.1
      refine ⟨⟨hcut, fun n => ⟨Nat.zero_le _, le_rfl⟩⟩, n, e.step, h2, h3, ?_, h4⟩
      refine piece_bad (e := e) (by rw [P562.readMosaicPiece_request]; rfl) (by rw [P562.readMosaicPiece_request]; rfl)
        ?_ h1 h5 ?_ ?_ hsz hbad
      all_goals simp [readMosaicPiece, MosaicRequest.address, hj, h1, sliceOf]
  · rcases hj : mosaicJump x a P cut true (m.2[i]?.getD 0) with _ | ⟨n, e⟩
    · have := hv.2.1
      simp [readMosaicPiece, MosaicRequest.address, hj] at this
    · obtain ⟨s, runs, h1, h2, h3, h4, h5⟩ := jump_core hj
      have h6 := hv.2.2.2
      rw [P562.readMosaicPiece_request] at h6
      obtain ⟨hcut, -, -, -, -, h7, h8, h9, -⟩ := h6
      have h10 : (readMosaicPiece x P (mosaicRequests h) m i (.chunk a cut t u)).outerStart =
          (sliceOf m (.chunk a cut t u)).1 runs.length := by
        simp [readMosaicPiece, MosaicRequest.address, hj, h1, sliceOf]
      have h11 : (readMosaicPiece x P (mosaicRequests h) m i (.chunk a cut t u)).outerStop =
          (sliceOf m (.chunk a cut t u)).2 runs.length := by
        simp [readMosaicPiece, MosaicRequest.address, hj, h1, sliceOf]
      rw [h10, h11] at h9
      refine ⟨⟨hcut, floors_ok h7 h8 h9⟩, n, e.step, h2, h3, ?_, h4⟩
      refine piece_bad (e := e) (by rw [P562.readMosaicPiece_request]; rfl) (by rw [P562.readMosaicPiece_request]; rfl)
        ?_ h1 h5 h10 h11 hsz hbad
      simp [readMosaicPiece, MosaicRequest.address, hj]

/-! ### Sweeps -/

/-- A stopping rule at the begin of a sweep, or one step after it. -/
def beginRule (P : ℝ) (q : MosaicRequests) (m : MosaicMarks) (a : S12.Address) : MosaicTime → Rule
  | .beforeJump i | .afterJump i => fun w => (chosen P q m a i w).map (· + 1)
  | t => clock (stepOf P q m a t [])

theorem begin_stops (P q m a) (t : MosaicTime) : Stops (beginRule P q m a t) := by
  cases t <;> first | exact chosen_stops P q m a _ | exact clock_stops _

/-- After the begin of the sweep there are `L` steps which cut off no boundary. -/
def DeadSet (P : ℝ) (q : MosaicRequests) (m : MosaicMarks) (a : S12.Address) (t : MosaicTime) (L : ℕ) :
    Set (List Step) :=
  {w | ∃ l, beginRule P q m a t w = some l ∧ l + L ≤ w.length ∧
    ∀ i st, l ≤ i → i < l + L → w[i]? = some st → st.child = 0}

theorem deadSet_nil {P q m a t} {L : ℕ} (hL : 0 < L) : ([] : List Step) ∉ DeadSet P q m a t L := by
  rintro ⟨l, -, h, -⟩
  simp only [List.length_nil] at h
  omega

theorem sweep_word {h : ℕ} (hx : finiteMosaicAdmissible x P h m) {i : ℕ} {a : S12.Address} {t u : MosaicTime}
    (hp : readMosaicPiece x P (mosaicRequests h) m i (.sweep a t u) ∈ finiteMosaicPieces x P h m) {L : ℕ}
    (hL : L + 1 ≤ (readMosaicPiece x P (mosaicRequests h) m i (.sweep a t u)).last -
      (readMosaicPiece x P (mosaicRequests h) m i (.sweep a t u)).first)
    (hdead : ∀ e ∈ (readMosaicPiece x P (mosaicRequests h) m i (.sweep a t u)).events, e.child.filling.1 = 0) :
    word x a ∈ DeadSet P (mosaicRequests h) m a t L := by
  have hv := (hx.2.1 _ hp).2.2.2
  rw [P562.readMosaicPiece_request] at hv
  obtain ⟨ht, -, h1, h2⟩ := hv
  set f := requestStep x P (mosaicRequests h) m a t with hf
  set l := requestStep x P (mosaicRequests h) m a u with hl
  change L + 1 ≤ l - f at hL
  change (((mosaicTrace x a).drop f).take (l - f)).length = l - f at h2
  change ∀ e ∈ ((mosaicTrace x a).drop f).take (l - f), e.child.filling.1 = 0 at hdead
  have hlen : (word x a).length = (mosaicTrace x a).length := by simp [word]
  rw [List.length_take, List.length_drop] at h2
  have h3 : ∀ j st, f ≤ j → j < l → (word x a)[j]? = some st → st.child = 0 := by
    intro j st hj hj' hst
    rw [word_get] at hst
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 hst
    rw [trace_child (List.mem_of_getElem? he)]
    refine hdead e (List.mem_of_getElem? (i := j - f) ?_)
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, show f + (j - f) = j by omega, he]
  have h4 : ∃ b, beginRule P (mosaicRequests h) m a t (word x a) = some b ∧ f ≤ b ∧ b ≤ f + 1 := by
    have hf' := requestStep_eq x P (mosaicRequests h) m a t
    rw [← hf] at hf'
    cases t with
    | stop => exact absurd rfl ht.2.1
    | start =>
      refine ⟨f, ?_, le_rfl, by omega⟩
      change clock 0 _ = _
      rw [show f = 0 from hf']
      exact ite_eq_left (Nat.zero_le _)
    | mark a' b' k =>
      refine ⟨f, ?_, le_rfl, by omega⟩
      change clock ⌊F05.peelingTime P * mosaicTime m (.mark a' b' k)⌋₊ _ = _
      rw [show ⌊F05.peelingTime P * mosaicTime m (.mark a' b' k)⌋₊ = f from hf'.symm]
      exact ite_eq_left (by rw [hlen]; omega)
    | beforeJump j =>
      have h5 := ht.2.2 j (.inl rfl)
      rw [designated_eq] at h5
      obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 h5
      have h6 : f = n := by rw [hf']; simp [stepOf, hn]
      exact ⟨n + 1, by simp [beginRule, hn], by omega, by omega⟩
    | afterJump j =>
      have h5 := ht.2.2 j (.inr rfl)
      rw [designated_eq] at h5
      obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 h5
      have h6 : f = n + 1 := by rw [hf']; simp [stepOf, hn]
      exact ⟨n + 1, by simp [beginRule, hn], by omega, by omega⟩
  obtain ⟨b, hb, hb1, hb2⟩ := h4
  exact ⟨b, hb, by rw [hlen]; omega, fun j st hj hj' => h3 j st (by omega) (by omega)⟩

/-- Long sweeps are alive. -/
theorem deadSet_le {δ : ℝ} (hδ : 0 < δ) : ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ (P : ℝ) (q m a t) (b : SideLengths),
    peelingSequenceLaw b {s | stopWord s ∈ DeadSet P q m a t L} ≤ ENNReal.ofReal δ := by
  obtain ⟨θ, hθ, h⟩ := zero_child
  have h1 := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hθ
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.1 (h1.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hδ)))
  exact ⟨L₀, fun L hL P q m a t b => (bare_after h (begin_stops P q m a t) L b fun w hw => hw).trans (hL₀ L hL).le⟩

end CriticalFK.P1594
