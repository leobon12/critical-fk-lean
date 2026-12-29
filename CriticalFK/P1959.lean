import CriticalFK.P1923Plan
import CriticalFK.P1959Ring

/-! P1959: `P1923.Gap5`. Two charts of one code with the same numbers of large steps in every request have the same number of
large steps before every designated jump. Induction over the end of a sweep or jump in the first chart: its beginning is the end of
another request, which is the same request in both charts. So the matching of children and jumps is the same. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1959
open I01 P1923

variable {c : FiniteChartCode} {x x' : PalmSample} {P P' : ℝ} {m m' : MosaicMarks}

/-- Number of entries below n. -/
def below (L : List ℕ) (n : ℕ) : ℕ := (L.filter fun l => decide (l < n)).length

theorem below_add {k n : ℕ} (h : k ≤ n) : ∀ L : List ℕ,
    below L n = below L k + (L.filter fun l => decide (k ≤ l ∧ l < n)).length
  | [] => rfl
  | l :: L => by
    have ih := below_add h L
    unfold below at ih ⊢
    simp only [List.filter_cons]
    by_cases h1 : l < k
    · simp [h1, h1.trans_le h, not_le.2 h1] at ih ⊢; omega
    · by_cases h2 : l < n <;> simp [h1, h2, not_lt.1 h1] at ih ⊢ <;> omega

theorem get_iff {n : ℕ} : ∀ {L : List ℕ}, L.Pairwise (· < ·) → ∀ r : ℕ, L[r]? = some n ↔ n ∈ L ∧ below L n = r
  | [], _, r => by simp
  | l :: L, h, r => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    have ih := get_iff (n := n) h2
    have h0 : ∀ k, k ≤ l → below L k = 0 := fun k hk => by
      unfold below
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro b hb
      have := h1 b hb
      simp; omega
    have hc : below (l :: L) n = below L n + if l < n then 1 else 0 := by
      unfold below; by_cases hl : l < n <;> simp [hl]
    rw [hc, List.mem_cons]
    cases r with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq]
      constructor
      · rintro rfl; exact ⟨.inl rfl, by simp [h0]⟩
      · rintro ⟨h3 | h3, h4⟩
        · exact h3.symm
        · have := h1 n h3; simp [this] at h4
    | succ r =>
      simp only [List.getElem?_cons_succ, ih]
      constructor
      · rintro ⟨h3, h4⟩; exact ⟨.inr h3, by simp [h1 n h3, h4]⟩
      · rintro ⟨h3 | h3, h4⟩
        · subst h3; simp [h0] at h4
        · exact ⟨h3, by simpa [h1 n h3] using h4⟩

theorem sorted (x : PalmSample) (a : S12.Address) (R : ℝ) (κ : ℚ) (up : Bool) :
    (mosaicJumpIndices x a R κ up).Pairwise (· < ·) := List.pairwise_lt_range.filter _

/-- The jump which a time next to a jump names. -/
theorem named (hx : c.Realized x P m) {a : S12.Address} {i : ℕ}
    (h : (designatedStep x P (P1752.reqs c) m a i).isSome) :
    ∃ r, (P1752.reqs c)[i]? = some r ∧ r.isJump = true ∧ r.address = a ∧
      requestStep x P (P1752.reqs c) m a (.beforeJump i) = (P1752.pieceOf c x P m i r).first ∧
      requestStep x P (P1752.reqs c) m a (.afterJump i) = (P1752.pieceOf c x P m i r).last := by
  obtain ⟨r, hr, hj, ha⟩ : ∃ r, (P1752.reqs c)[i]? = some r ∧ r.isJump = true ∧ r.address = a := by
    rcases hr : (P1752.reqs c)[i]? with _ | r
    · simp [designatedStep, hr] at h
    · refine ⟨r, rfl, ?_⟩
      cases r <;> simp only [designatedStep, hr, Option.isSome_none, Bool.false_eq_true] at h <;>
        split_ifs at h with h1 <;> first | exact ⟨rfl, h1⟩ | simp at h
  obtain ⟨h1, -⟩ := P865.jump_step hr hj (P1752.piece_valid hx hr).1
  obtain ⟨e, -, h2, -⟩ := P1960.jump_get hx hr hj
  rw [ha, P865.firstAt_eq hr] at h1
  exact ⟨r, hr, hj, ha, by simp only [requestStep, h1]; rfl, by simp only [requestStep, h1]; exact h2.symm⟩

/-- The first step is the same in the other chart, too. -/
theorem carry (hx : c.Realized x P m) (hA : Apart c P m x) (hx' : c.Realized x' P' m') (hL : P1300.Linked (P1752.reqs c))
    {i j : ℕ} {r s : MosaicRequest} (hi : (P1752.reqs c)[i]? = some r) (hj : (P1752.reqs c)[j]? = some s) (hr : r.isJump = true)
    (hs : s.isJump = true) (ha : r.address = s.address)
    (hf : (P1752.pieceOf c x P m i r).first = (P1752.pieceOf c x P m j s).first) :
    (P1752.pieceOf c x' P' m' i r).first = (P1752.pieceOf c x' P' m' j s).first := by
  by_cases hij : i = j
  · subst hij; obtain rfl := Option.some.inj (hi.symm.trans hj); rfl
  · obtain ⟨h1, h2, h3⟩ := coincide hx hA hi hj hr hs ha hf hij
    obtain ⟨s', e1, -, e2⟩ := (P1752.mem_ringOf hx' hL hi h1).1 ((P1752.mem_ringOf hx hL hi h1).2 ⟨s, hj, h2, h3⟩)
    obtain rfl := Option.some.inj (hj.symm.trans e1)
    rcases P1752.same_ring h1 e2 with ⟨-, h⟩ | ⟨t, u, -, -, rfl, -⟩
    · exact h
    · cases hr

/-- Large steps of the caller before the step n. -/
abbrev cnt (x : PalmSample) (a : S12.Address) (κ : ℚ) (up : Bool) (n : ℕ) : ℕ := below (mosaicJumpIndices x a (palmBlue x) κ up) n

theorem cnt_last (hx : c.Realized x P m) {i : ℕ} {r : MosaicRequest} (hi : (P1752.reqs c)[i]? = some r)
    (hr : r.isSweep = true ∨ r.isJump = true) (κ : ℚ) (up : Bool) :
    (P1752.pieceOf c x P m i r).first < (P1752.pieceOf c x P m i r).last ∧
    cnt x r.address κ up (P1752.pieceOf c x P m i r).last =
      cnt x r.address κ up (P1752.pieceOf c x P m i r).first + sweepBig c P m x i κ up := by
  have h : (P1752.pieceOf c x P m i r).first < (P1752.pieceOf c x P m i r).last := by
    rcases hr with h | h
    · exact (P1752.durOf_eq hx hi h).1
    · obtain ⟨_, -, h, -⟩ := P1960.jump_get hx hi h; omega
  refine ⟨h, ?_⟩
  simp only [sweepBig, hi]
  exact below_add h.le _

/-- **Where a sweep or a jump begins, another one ends, the same in both charts.** -/
theorem previous (H : H22.Whole c P m x) (hA : Apart c P m x) (H' : H22.Whole c P' m' x') {i : ℕ} {r : MosaicRequest}
    (hi : (P1752.reqs c)[i]? = some r) (hr : r.isSweep = true ∨ r.isJump = true) :
    ((P1752.pieceOf c x P m i r).first = 0 ∧ (P1752.pieceOf c x' P' m' i r).first = 0) ∨
    ∃ j s, (P1752.reqs c)[j]? = some s ∧ (s.isSweep = true ∨ s.isJump = true) ∧ s.address = r.address ∧
      (P1752.pieceOf c x P m j s).last = (P1752.pieceOf c x P m i r).first ∧
      (P1752.pieceOf c x' P' m' j s).last = (P1752.pieceOf c x' P' m' i r).first := by
  have hL := H.2.1.2.1
  rcases hr with hr | hr
  · cases r with
    | sweep a t u =>
      have hv := (P1752.piece_valid H.1 hi).1.2.2.2
      have hv' := (P1752.piece_valid H'.1 hi).1.2.2.2
      rw [P562.readMosaicPiece_request] at hv hv'
      cases t with
      | start => exact .inl ⟨rfl, rfl⟩
      | stop => exact absurd rfl hv.1.2.1
      | mark lo hi' k =>
        right
        obtain ⟨s, hs, he⟩ := hL _ (List.mem_of_getElem? hi) lo hi' k rfl
        obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hs
        have h1 : P1752.timeAt (.sweep a (.mark lo hi' k) u) false = some (.mark lo hi' k) := rfl
        have h2 := P1752.ends_time he
        obtain ⟨-, -, hax⟩ := H.1.1.1.2.2 i j _ s hi hj _ _ _ _ k (P1752.timeAt_mem h1) (P1752.timeAt_mem h2)
        have e := (P1752.spot_same H.1 hi hj h1 h2).2.2
        have e' := (P1752.spot_same H'.1 hi hj h1 h2).2.2
        cases s with
        | sweep a' t' u' =>
          simp only [markAxis, Prod.mk.injEq, true_and, and_true] at hax
          subst hax
          exact ⟨j, _, hj, .inl rfl, rfl, (congrArg Prod.fst e).symm, (congrArg Prod.fst e').symm⟩
        | _ => first | (simp [markAxis] at hax; done) | (simp [P1300.endsAt] at he; done)
      | afterJump j =>
        right
        obtain ⟨s, hj, h1, h2, -, h3⟩ := named H.1 (hv.1.2.2 j (.inr rfl))
        obtain ⟨s', hj', -, -, -, h3'⟩ := named H'.1 (hv'.1.2.2 j (.inr rfl))
        obtain rfl := Option.some.inj (hj.symm.trans hj')
        exact ⟨j, s, hj, .inr h1, h2, h3.symm, h3'.symm⟩
      | beforeJump j =>
        exfalso
        obtain ⟨s, hj, h1, h2, h3, -⟩ := named H.1 (hv.1.2.2 j (.inl rfl))
        have h3 : (P1752.pieceOf c x P m i (.sweep a (.beforeJump j) u)).first = (P1752.pieceOf c x P m j s).first := h3
        have h4 := (cnt_last H.1 hi (.inl rfl) 0 true).1
        have h5 := (cnt_last H.1 hj (.inr h1) 0 true).1
        have hij : i ≠ j := by rintro rfl; obtain rfl := Option.some.inj (hi.symm.trans hj); cases h1
        have h6 := (P865.adm_of H.1.1).separate i _ j s hi hj hij
        unfold MosaicPiece.Separate at h6
        rw [P562.readMosaicPiece_request, P562.readMosaicPiece_request] at h6
        cases s <;> first | (cases h1; done) | skip
        all_goals
          rcases h6 h2.symm with h7 | h7 | h7
          · exact absurd (h4.trans_le (h7.trans h3.ge)) (lt_irrefl _)
          · exact absurd (h5.trans_le (h7.trans h3.le)) (lt_irrefl _)
          · exact absurd h7.1 (by simp [MosaicRequest.isJump])
    | _ => cases hr
  · right
    obtain ⟨q, hq, ⟨t, i', he⟩, hl⟩ := H.2.2.2.1 _ (P1752.piece_valid H.1 hi).2 (by rw [P562.readMosaicPiece_request]; exact hr)
    obtain ⟨j, hj, hq'⟩ := P1302.piece_read hq
    rw [he, P562.readMosaicPiece_request] at hj hq'
    have hv := (P1752.piece_valid H.1 hj).1.2.2.2
    have hv' := (P1752.piece_valid H'.1 hj).1.2.2.2
    rw [P562.readMosaicPiece_request] at hv hv'
    obtain ⟨s, hs, h1, h2, h3, -⟩ := named H.1 (hv.2.1.2.2 i' (.inl rfl))
    obtain ⟨s', hs', -, -, h3', -⟩ := named H'.1 (hv'.2.1.2.2 i' (.inl rfl))
    obtain rfl := Option.some.inj (hs.symm.trans hs')
    rw [hq'] at hl
    exact ⟨j, _, hj, .inl rfl, rfl, hl, h3'.trans (carry H.1 hA H'.1 hL hs hi h1 hr h2 (h3.symm.trans hl))⟩

/-- **The numbers of large steps before the end of a request are the same in both charts.** -/
theorem same (H : H22.Whole c P m x) (hA : Apart c P m x) (H' : H22.Whole c P' m' x') {κ : ℚ} {up : Bool}
    (hN : ∀ i, sweepBig c P m x i κ up = sweepBig c P' m' x' i κ up) : ∀ (n i : ℕ) (r : MosaicRequest),
      (P1752.reqs c)[i]? = some r → (r.isSweep = true ∨ r.isJump = true) → (P1752.pieceOf c x P m i r).first = n →
      cnt x r.address κ up (P1752.pieceOf c x P m i r).first = cnt x' r.address κ up (P1752.pieceOf c x' P' m' i r).first := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i r hi hr hn
    rcases previous H hA H' hi hr with ⟨h1, h2⟩ | ⟨j, s, hj, hs, ha, h1, h2⟩
    · rw [h1, h2]; simp [cnt, below]
    · obtain ⟨h3, h4⟩ := cnt_last H.1 hj hs κ up
      obtain ⟨-, h4'⟩ := cnt_last H'.1 hj hs κ up
      have h5 := ih _ (by omega) j s hj hs rfl
      rw [← h1, ← h2, ← ha, h4, h4', h5, hN]

theorem childStep_eq (x : PalmSample) (b : S12.Address) : P1302.childStep x b = (childName b).bind fun z =>
    if z.2.1 ≤ 0 then none else (mosaicJumpIndices x b.dropLast (palmBlue x) z.2.1 z.1)[z.2.2]? := by
  unfold P1302.childStep childName
  cases b.getLast? <;> rfl

/-- One step is large if and only if its request counts it. -/
theorem large_iff (hx : c.Realized x P m) {j : ℕ} {r : MosaicRequest} (hj : (P1752.reqs c)[j]? = some r) (hr : r.isJump = true)
    (κ : ℚ) (up : Bool) : (P1752.pieceOf c x P m j r).first ∈ mosaicJumpIndices x r.address (palmBlue x) κ up ↔
      0 < sweepBig c P m x j κ up := by
  obtain ⟨_, -, h, -⟩ := P1960.jump_get hx hj hr
  simp only [sweepBig, hj, List.length_pos_iff_exists_mem, List.mem_filter, decide_eq_true_eq]
  constructor
  · exact fun h1 => ⟨_, h1, le_rfl, by omega⟩
  · rintro ⟨l, h1, h2, h3⟩
    rwa [show (P1752.pieceOf c x P m j r).first = l by omega]

/-- **`P1923.Gap5`**: the numbers of large steps in the requests fix the matching. -/
theorem Gap5_of : CriticalFK.P1923.Gap5 := by
  intro c _ P P' _ _ m x m' x' H hA H' _ hN _ J hJ b hb h1 h2
  obtain ⟨r, hr, hj, ha, hs⟩ := hJ b hb h1 h2
  refine ⟨r, hr, hj, ha, ?_⟩
  rw [childStep_eq] at hs ⊢
  obtain ⟨⟨f, κ, ρ⟩, hz, hs⟩ := Option.bind_eq_some_iff.1 hs
  rw [hz, Option.bind_some]
  dsimp only at hs ⊢
  split_ifs at hs ⊢ with hκ
  have hN := fun i => hN i κ ⟨not_le.1 hκ, b, hb, f, ρ, hz⟩ f
  rw [← ha, get_iff (sorted _ _ _ _ _)] at hs ⊢
  refine ⟨?_, ?_⟩
  · rw [large_iff H'.1 hr hj, ← hN]; exact (large_iff H.1 hr hj _ _).1 hs.1
  · exact (same H hA H' hN _ _ r hr (.inr hj) rfl).symm.trans hs.2

end CriticalFK.P1959
