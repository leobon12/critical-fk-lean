import CriticalFK.P1960Defs

/-! P1960: the numbers `sweepBig`, `jumpBig` of a whole chart are read from the words of the key and the signs of the forms. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal BigOperators
namespace CriticalFK.P1960
open I01 P1402 P1923

variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks}

def outerSize : F14.Step → ℕ
  | .bridge _ k => k
  | .face _ runs => runs.length

def Big (θ : ℝ) (up : Bool) : F14.Step → Prop
  | .bridge _ k => up = false ∧ θ < k
  | .face _ runs => up = true ∧ θ < max (runs.length : ℝ) runs.sum

theorem range_count {α : Type} (Q : α → Prop) : ∀ (T : List α) (p : ℕ → Prop), (∀ i, p i ↔ ∃ e, T[i]? = some e ∧ Q e) →
    ∀ l r, ((((List.range T.length).filter fun i => decide (p i)).filter fun i => decide (l ≤ i ∧ i < r)).length =
      ((T.drop l).take (r - l)).countP fun e => decide (Q e))
  | [], p, h, l, r => by simp
  | e :: T, p, h, l, r => by
    have h0 : p 0 ↔ Q e := by simp [h]
    have ih := range_count Q T (fun i => p (i+1)) (fun i => by simp [h])
    rw [List.filter_filter, ← List.countP_eq_length_filter, List.length_cons, List.range_succ_eq_map, List.countP_cons, List.countP_map]
    simp only [List.filter_filter, ← List.countP_eq_length_filter] at ih
    cases r with
    | zero => simp [Function.comp_def]
    | succ r =>
      cases l with
      | zero =>
        have := ih 0 r
        simp only [Nat.zero_le, true_and, Nat.sub_zero, List.drop_zero] at this
        simp only [Function.comp_def, Nat.zero_le, true_and, Nat.succ_eq_add_one, Nat.add_lt_add_iff_right, this, Nat.sub_zero, List.drop_zero, List.take_succ_cons,
          List.countP_cons, h0]
        simp
      | succ l =>
        have := ih l r
        simp only [Function.comp_def, Nat.succ_eq_add_one, Nat.add_lt_add_iff_right, Nat.add_le_add_iff_right, this, List.drop_succ_cons, Nat.add_sub_add_right]
        simp

theorem indices_eq (a : S12.Address) (κ : ℚ) (up : Bool) (R : ℝ) : mosaicJumpIndices x a R κ up =
    (List.range (mosaicTrace x a).length).filter fun i => decide (∃ e, (mosaicTrace x a)[i]? = some e ∧ Big (κ * R) up e.step) := by
  unfold mosaicJumpIndices
  refine List.filter_congr fun i _ => ?_
  rcases h : (mosaicTrace x a)[i]? with _ | e
  · simp
  · rcases hs : e.step with ⟨s, k⟩ | ⟨s, runs⟩ <;> cases up <;> simp [hs, Big]

/-- The number of large steps between two times. -/
theorem sweepBig_eq {i r} (hi : (P1752.reqs c)[i]? = some r) (κ : ℚ) (up : Bool) : sweepBig c P m x i κ up =
    (((mosaicTrace x r.address).drop (P1752.pieceOf c x P m i r).first).take
      ((P1752.pieceOf c x P m i r).last - (P1752.pieceOf c x P m i r).first)).countP fun e => decide (Big (κ * palmBlue x) up e.step) := by
  simp only [sweepBig, hi]
  rw [indices_eq]
  convert range_count (fun e : PeelEvent (ST1.representative x.2.1.1.1) => Big (κ * palmBlue x) up e.step) _ _ (fun _ => Iff.rfl) _ _

theorem sweepBig_none {i} (hi : (P1752.reqs c)[i]? = none) (κ : ℚ) (up : Bool) : sweepBig c P m x i κ up = 0 := by
  simp [sweepBig, hi]

theorem mem_big {a : S12.Address} {κ : ℚ} {up : Bool} {l : ℕ} {e} (he : (mosaicTrace x a)[l]? = some e) :
    l ∈ mosaicJumpIndices x a (palmBlue x) κ up ↔ Big (κ * palmBlue x) up e.step := by
  rw [indices_eq, List.mem_filter, decide_eq_true_iff, he]
  simp [(List.getElem?_eq_some_iff.1 he).1]

theorem sides (H : H22.Whole c P m x) {i r} (hi : (P1752.reqs c)[i]? = some r) {e}
    (he : e ∈ (P1752.pieceOf c x P m i r).events) {s runs} (hs : e.step = .face s runs) :
    |(runs.sum : ℝ) - runs.length| ≤ P ^ (3/4 : ℝ) :=
  H.2.1.1 _ (P1752.piece_valid H.1 hi).2 e he s runs hs

/-- The form of a jump reads its size. -/
theorem size_key (H : H22.Whole c P m x) {j r} (hj : (P1752.reqs c)[j]? = some r) (hr : r.isJump = true) {e}
    (he : (P1752.pieceOf c x P m j r).events = [e]) :
    lin c (sizeForm c j) (keyScales c P (rawChartKey c x P m)) = outerSize e.step / P := by
  obtain ⟨e', he', -, -, hk⟩ := jump_get H.1 hj hr
  obtain rfl : e = e' := by rw [he] at he'; simpa using he'
  cases r with
  | bridge a ε =>
    obtain ⟨s, k, hs⟩ : ∃ s k, e.step = .bridge s k := by simpa [isUp] using hk
    simp only [sizeForm, hj]
    rw [lin_key H.1 (bridge_mem hj) (by simp)]
    have hp : (finiteMosaicPieces x P c.key.requests m)[j]? = some (P1752.pieceOf c x P m j (.bridge a ε)) := P1302.piece_at hj
    simp only [mosaicFirstValue, hp, Option.bind_some, he, List.head?_cons, Option.map_some, hs, outerSize]
    simp
  | face a ε =>
    obtain ⟨s, runs, hs⟩ : ∃ s runs, e.step = .face s runs := by simpa [isUp] using hk
    simp only [sizeForm, hj]
    rw [lin_outer H.1 hj rfl]
    congr 2
    rcases hj' : mosaicJump x a P ε true (m.2[j]?.getD 0) with _ | ⟨n, e1⟩
    · simp [readMosaicPiece, MosaicRequest.address, hj'] at he
    · simp [readMosaicPiece, MosaicRequest.address, hj'] at he
      subst he
      simp [readMosaicPiece, MosaicRequest.address, hj', hs, outerSize, MosaicPiece.outerCount]
  | chunk a ε t u =>
    obtain ⟨n, e1, side, runs, h1, h2, h3, -⟩ := P1752.chunk_jump H.1 hj
    have h4 := P1752.ring_length H.1 H.2.1.2.1 hj rfl
    have : e = e1 := by simp [readMosaicPiece, MosaicRequest.address, h1] at he; exact he.symm
    subst this
    simp only [sizeForm, hj, h2, outerSize]
    rw [← h3, show (P1302.place (P1752.pieceOf c x P m j (.chunk a ε t u))).2 = _ from h4, lin_sum]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨b, hb, hb'⟩ := P1752.ring_cut hi
    rw [lin_outer H.1 hb (P1752.cut_chunk hb'), P1752.outerOf_eq hb hb']
    rfl
  | _ => cases hr

theorem cut_key (hP : 1 < P) (H : H22.Whole c P m x) {j r} (hj : (P1752.reqs c)[j]? = some r) (hr : r.isJump = true) {e}
    (he : (P1752.pieceOf c x P m j r).events = [e]) (κ : ℚ) :
    P * lin c (cutForm c j κ) (keyScales c P (rawChartKey c x P m)) = outerSize e.step - κ * palmBlue x := by
  rw [cutForm, lin_sub, lin_smul, size_key H hj hr he, lin_central H.1]
  field_simp

/-- **A designated jump is large if its form is positive.** -/
theorem big_sign (hP : 1 < P) (H : H22.Whole c P m x) {j r} (hj : (P1752.reqs c)[j]? = some r) (hr : r.isJump = true) {e}
    (he : (P1752.pieceOf c x P m j r).events = [e]) {κ : ℚ}
    (hb : P ^ (3/4 : ℝ) < P * |lin c (cutForm c j κ) (keyScales c P (rawChartKey c x P m))|) (up : Bool) :
    Big (κ * palmBlue x) up e.step ↔ up = isUp r ∧ 0 < lin c (cutForm c j κ) (keyScales c P (rawChartKey c x P m)) := by
  obtain ⟨e', he', -, -, hk⟩ := jump_get H.1 hj hr
  obtain rfl : e = e' := by rw [he] at he'; simpa using he'
  have h1 := cut_key hP H hj hr he κ
  have hP0 : 0 < P := by linarith
  set z := lin c (cutForm c j κ) (keyScales c P (rawChartKey c x P m))
  have hz : 0 < z ↔ 0 < P * z := (mul_pos_iff_of_pos_left hP0).symm
  rw [hz]
  rw [← abs_of_pos hP0, ← abs_mul, abs_of_pos hP0] at hb
  rw [h1] at hb ⊢
  cases hu : isUp r with
  | false =>
    obtain ⟨s, k, hs⟩ : ∃ s k, e.step = .bridge s k := by simpa [hu] using hk
    simp only [hs, Big, outerSize, sub_pos]
  | true =>
    obtain ⟨s, runs, hs⟩ : ∃ s runs, e.step = .face s runs := by simpa [hu] using hk
    have h2 := abs_le.1 (sides H hj (by rw [he]; simp) hs)
    simp only [hs, Big, outerSize, sub_pos] at hb ⊢
    refine and_congr_right fun _ => ⟨fun h => ?_, fun h => h.trans_le (le_max_left _ _)⟩
    by_contra h3
    rw [abs_of_nonpos (by linarith)] at hb
    rcases lt_max_iff.1 h with h | h <;> linarith

/-- The word of a sweep. -/
theorem word_eq {i a t u} (hi : (P1752.reqs c)[i]? = some (.sweep a t u)) :
    keyWord c (rawChartKey c x P m) (sweepRank (P1752.reqs c) i) =
      (P1752.pieceOf c x P m i (.sweep a t u)).events.map fun e => S08.forgetStep e.step := by
  rw [P562.raw_key_word, actualSweep, P865.sweep_value hi rfl]
  simp [eventDecoration, Function.comp_def]

theorem moves_eq (θ : ℝ) (up : Bool) (E : List (PeelEvent (ST1.representative x.2.1.1.1))) :
    bigMoves (E.map fun e => S08.forgetStep e.step) up θ =
      E.countP fun e => if up then decide (θ < (e.step.increment : ℝ)) else decide (θ < -(e.step.increment : ℝ)) := by
  rw [bigMoves, ← List.countP_eq_length_filter, List.countP_map]
  rfl

/-- **Large steps of a sweep between two numbers of its word.** -/
theorem sweep_between (H : H22.Whole c P m x) {i a t u} (hi : (P1752.reqs c)[i]? = some (.sweep a t u)) {κ : ℚ} (hκ : 0 < κ) (up : Bool) :
    bigMoves (keyWord c (rawChartKey c x P m) (sweepRank (P1752.reqs c) i)) up (κ * palmBlue x + 2) ≤ sweepBig c P m x i κ up ∧
      sweepBig c P m x i κ up ≤ bigMoves (keyWord c (rawChartKey c x P m) (sweepRank (P1752.reqs c) i)) up
        (κ * palmBlue x - P ^ (3/4 : ℝ) - 2) := by
  have h0 : 0 ≤ (κ : ℝ) * palmBlue x := by positivity
  have hp : 0 ≤ P ^ (3/4 : ℝ) := Real.rpow_nonneg (by linarith [((P865.adm_of H.1.1).valid i _ hi).1]) _
  rw [word_eq hi, moves_eq, moves_eq, sweepBig_eq hi]
  change _ ≤ (P1752.pieceOf c x P m i (.sweep a t u)).events.countP _ ∧ (P1752.pieceOf c x P m i (.sweep a t u)).events.countP _ ≤ _
  constructor <;> refine List.countP_mono_left fun e he h => ?_
  · rcases hs : e.step with ⟨s, k⟩ | ⟨s, runs⟩ <;> cases up <;> simp [hs, Big, F14.Step.increment] at h ⊢ <;> first | linarith | skip
    exact .inl (by linarith)
  · rcases hs : e.step with ⟨s, k⟩ | ⟨s, runs⟩ <;> cases up <;> simp [hs, Big, F14.Step.increment] at h ⊢
    · linarith
    · have h2 := abs_le.1 (sides H hi he hs)
      push_cast at h2
      rcases h with h | h <;> linarith

/-- Large steps of a request which is not a sweep. -/
theorem other_big {i r} (hi : (P1752.reqs c)[i]? = some r) (hr : r.isSweep = false) (hj : r.isJump = false)
    (κ : ℚ) (up : Bool) : sweepBig c P m x i κ up = 0 := by
  have : (P1752.pieceOf c x P m i r).last = (P1752.pieceOf c x P m i r).first := by
    cases r <;> first | (cases hj; done) | (cases hr; done) | rfl
  rw [sweepBig_eq hi, this]; simp

theorem jump_count (H : H22.Whole c P m x) {i r} (hi : (P1752.reqs c)[i]? = some r) (hr : r.isJump = true) {e}
    (he : (P1752.pieceOf c x P m i r).events = [e]) (κ : ℚ) (up : Bool) :
    sweepBig c P m x i κ up = if Big (κ * palmBlue x) up e.step then 1 else 0 := by
  obtain ⟨e', he', h1, h2, -⟩ := jump_get H.1 hi hr
  obtain rfl : e = e' := by rw [he] at he'; simpa using he'
  obtain ⟨h3, h4⟩ := List.getElem?_eq_some_iff.1 h2
  rw [sweepBig_eq hi, h1, Nat.add_sub_cancel_left, List.drop_eq_getElem_cons h3, h4]
  simp [List.countP_cons]

theorem jumpBig_eq (H : H22.Whole c P m x) {j r} (hj : (P1752.reqs c)[j]? = some r) (hr : r.isJump = true) {e}
    (he : (P1752.pieceOf c x P m j r).events = [e]) (κ : ℚ) : jumpBig c P m x j κ ↔ Big (κ * palmBlue x) (isUp r) e.step := by
  obtain ⟨e', he', -, h2, -⟩ := jump_get H.1 hj hr
  obtain rfl : e = e' := by rw [he] at he'; simpa using he'
  unfold jumpBig
  constructor
  · rintro ⟨r', h, h'⟩
    obtain rfl := Option.some.inj (hj.symm.trans h)
    exact (mem_big h2).1 h'.2
  · exact fun h => ⟨r, hj, hr, (mem_big h2).2 h⟩

end CriticalFK.P1960
