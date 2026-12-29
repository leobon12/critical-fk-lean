import CriticalFK.P2014Low
import CriticalFK.P2014Count
import CriticalFK.P1958
import CriticalFK.P1959

/-! P2014. Two whole charts with the same numbers of large steps in each request have the same order of cuts, the same matching of children
and the same ranks. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2014
open I01 P1402 P1893 P1986
open P1302 (callers childStep readsTarget)
open P1751 (requests)
open P965 (IsCut)
open P1959 (previous carry below below_add get_iff)
open P1923 (Apart)

variable {c : FiniteChartCode} {x y : PalmSample} {P P' : ℝ} {m m' : MosaicMarks} {a : S12.Address}

/-- Where a cut is the start in both charts, or the end of one and the same sweep or jump. -/
theorem cut_two (D : Draft c P m x) (D' : Draft c P' m' y) (H : H22.Whole c P m x) (H' : H22.Whole c P' m' y) (hA : Apart c P m x)
    {t} (ht : IsCut c.key.requests a t) : (stp c P m x a t = 0 ∧ stp c P' m' y a t = 0) ∨
      ∃ i l u, Move c a i l u ∧ stp c P m x a u = stp c P m x a t ∧ stp c P' m' y a u = stp c P' m' y a t := by
  -- the beginning of a sweep or jump
  have key : ∀ {i l u}, Move c a i l u → (stp c P m x a l = 0 ∧ stp c P' m' y a l = 0) ∨
      ∃ i' l' u', Move c a i' l' u' ∧ stp c P m x a u' = stp c P m x a l ∧ stp c P' m' y a u' = stp c P' m' y a l := by
    intro i l u hm
    obtain ⟨r, h1, h2, h3, h4, h5⟩ := move_piece D hm
    obtain ⟨r', h1', h2', h3', h4', h5'⟩ := move_piece D' hm
    obtain rfl := Option.some.inj (h1.symm.trans h1')
    rcases previous H hA H' h1 h3 with ⟨g1, g2⟩ | ⟨j, s, g1, g2, g3, g4, g5⟩
    · exact .inl ⟨h4.symm.trans g1, h4'.symm.trans g2⟩
    · right
      obtain ⟨l', u', hm'⟩ : ∃ l' u', Move c a j l' u' := by
        rcases g2 with g2 | g2
        · obtain ⟨b, t, u, rfl⟩ : ∃ b t u, s = .sweep b t u := by cases s <;> first | exact ⟨_, _, _, rfl⟩ | cases g2
          obtain rfl : b = a := g3.trans h2
          exact ⟨t, u, .sweep g1⟩
        · exact ⟨_, _, .jump g1 (g3.trans h2) g2⟩
      obtain ⟨q, k1, -, -, -, k5⟩ := move_piece D hm'
      obtain ⟨q', k1', -, -, -, k5'⟩ := move_piece D' hm'
      obtain rfl := Option.some.inj (g1.symm.trans k1)
      obtain rfl := Option.some.inj (g1.symm.trans k1')
      exact ⟨j, l', u', hm', k5.symm.trans (g4.trans h4), k5'.symm.trans (g5.trans h4')⟩
  cases ht with
  | start => exact .inl ⟨rfl, rfl⟩
  | sweep_first h => obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 h; exact key (.sweep hi)
  | sweep_last h => obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 h; exact .inr ⟨i, _, _, .sweep hi, rfl, rfl⟩
  | before h1 h2 h3 => exact key (.jump h1 h2 h3)
  | after h1 h2 h3 => exact .inr ⟨_, _, _, .jump h1 h2 h3, rfl, rfl⟩
  | stop h =>
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 h
    have hv := (P1752.piece_valid H.1 hi).1.2.2.2
    rw [P562.readMosaicPiece_request] at hv
    cases t with
    | start => exact .inl ⟨rfl, rfl⟩
    | stop => exact absurd rfl hv.1.2.1
    | mark lo hi' k =>
      right
      obtain ⟨s, hs, he⟩ := H.2.1.2.1 _ h lo hi' k rfl
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hs
      have h1 : P1752.timeAt (.terminal a (.mark lo hi' k)) false = some (.mark lo hi' k) := rfl
      have h2 := P1752.ends_time he
      obtain ⟨-, -, hax⟩ := H.1.1.1.2.2 i j _ s hi hj _ _ _ _ k (P1752.timeAt_mem h1) (P1752.timeAt_mem h2)
      cases s with
      | sweep a' t' u' =>
        simp only [markAxis, Prod.mk.injEq, true_and, and_true] at hax
        subst hax
        obtain rfl : u' = .mark lo hi' k := by simpa [P1300.endsAt] using he
        exact ⟨j, _, _, .sweep hj, rfl, rfl⟩
      | _ => first | (exfalso; simp [markAxis] at hax; done) | (exfalso; simp [P1300.endsAt] at he; done)
    | afterJump j =>
      obtain ⟨s, hj, h1, h2, -⟩ := P1959.named H.1 (hv.1.2.2 j (.inr rfl))
      exact .inr ⟨j, _, _, .jump hj h2 h1, rfl, rfl⟩
    | beforeJump j =>
      obtain ⟨s, hj, h1, h2, -⟩ := P1959.named H.1 (hv.1.2.2 j (.inl rfl))
      exact key (.jump hj h2 h1)

/-- The first step of a designated jump. -/
theorem first_of (D : Draft c P m x) {i r} (hi : (requests c)[i]? = some r) (hj : r.isJump = true) (ha : r.address = a) :
    (P1752.pieceOf c x P m i r).first = stp c P m x a (.beforeJump i) := by
  subst ha; exact (jump_stp D hi hj).1.symm

/-- Two moves which end at one step of x end at one step of y. -/
theorem end_two (D : Draft c P m x) (D' : Draft c P' m' y) (H : H22.Whole c P m x) (H' : H22.Whole c P' m' y) (hA : Apart c P m x)
    {i l u i' l' u'} (h : Move c a i l u) (h' : Move c a i' l' u') (e : stp c P m x a u = stp c P m x a u') :
    stp c P' m' y a u = stp c P' m' y a u' := by
  have h1 := (move_lt D h).1
  have h2 := (move_lt D h').1
  have e1 : stp c P m x a l = stp c P m x a l' := by
    have g1 := cut_out D h h'.cuts.1
    have g2 := cut_out D h' h.cuts.1
    omega
  obtain ⟨r, a1, a2, a3, a4, a5⟩ := move_piece D h
  obtain ⟨r', b1, b2, b3, b4, b5⟩ := move_piece D h'
  by_cases hi : i = i'
  · subst hi
    obtain ⟨r, a1, -, -, -, a5⟩ := move_piece D' h
    obtain ⟨r', b1, -, -, -, b5⟩ := move_piece D' h'
    obtain rfl := Option.some.inj (a1.symm.trans b1)
    exact a5.symm.trans b5
  have hs := (adm' D).separate i r i' r' a1 b1 hi
  unfold MosaicPiece.Separate at hs
  rw [P562.readMosaicPiece_request, P562.readMosaicPiece_request] at hs
  have hjj : r.isJump = true ∧ r'.isJump = true := by
    cases r <;> simp only [MosaicRequest.isSweep, MosaicRequest.isJump, Bool.false_eq_true, or_self, false_or, or_false] at a3 <;>
      cases r' <;> simp only [MosaicRequest.isSweep, MosaicRequest.isJump, Bool.false_eq_true, or_self, false_or, or_false] at b3 <;>
        rcases hs (a2.trans b2.symm) with g | g | ⟨k1, k2, -⟩ <;> first | exact ⟨k1, k2⟩ | omega
  obtain ⟨j1, j2⟩ := hjj
  have hc := carry H.1 hA H'.1 H.2.1.2.1 a1 b1 j1 j2 (a2.trans b2.symm) (a4.trans (e1.trans b4.symm))
  have q1 := move_piece D' h
  have q2 := move_piece D' h'
  obtain ⟨s, c1, -, -, c4, c5⟩ := q1
  obtain ⟨s', d1, -, -, d4, d5⟩ := q2
  obtain rfl := Option.some.inj (a1.symm.trans c1)
  obtain rfl := Option.some.inj (b1.symm.trans d1)
  rw [← c5, ← d5, (jump_stp D' a1 j1).2.2, (jump_stp D' b1 j2).2.2]
  exact congrArg (· + 1) hc

/-- **The order of the cuts of a caller is syntax.** -/
theorem order_two (D : Draft c P m x) (D' : Draft c P' m' y) (H : H22.Whole c P m x) (H' : H22.Whole c P' m' y) (hA : Apart c P m x) :
    ∀ (n : ℕ) {t u}, IsCut c.key.requests a t → IsCut c.key.requests a u → stp c P m x a u = n →
      (stp c P m x a t < stp c P m x a u → stp c P' m' y a t < stp c P' m' y a u) ∧
      (stp c P m x a t = stp c P m x a u → stp c P' m' y a t = stp c P' m' y a u) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro t u ht hu hn
  rcases cut_two D D' H H' hA hu with ⟨h1, h2⟩ | ⟨i, l, u', hm, h1, h2⟩
  · refine ⟨fun h => by omega, fun h => ?_⟩
    rcases cut_two D D' H H' hA ht with ⟨h3, h4⟩ | ⟨i, l, u', hm, h3, h4⟩
    · rw [h2, h4]
    · have := (move_lt D hm).1; omega
  · have h3 := (move_lt D hm).1
    have h4 := (move_lt D' hm).1
    constructor
    · intro h
      have h5 := (cut_out D hm ht).resolve_right (by omega)
      have h6 := ih _ (by omega) ht hm.cuts.1 rfl
      rcases h5.lt_or_eq with h7 | h7
      · have := h6.1 h7; omega
      · have := h6.2 h7; omega
    · intro h
      rcases cut_two D D' H H' hA ht with ⟨h5, h6⟩ | ⟨i', l', u'', hm', h5, h6⟩
      · omega
      · rw [← h2, ← h6]
        exact end_two D D' H H' hA hm' hm (by omega)

theorem order_iff (D : Draft c P m x) (D' : Draft c P' m' y) (H : H22.Whole c P m x) (H' : H22.Whole c P' m' y) (hA : Apart c P m x)
    {t u} (ht : IsCut c.key.requests a t) (hu : IsCut c.key.requests a u) :
    (stp c P' m' y a t < stp c P' m' y a u ↔ stp c P m x a t < stp c P m x a u) ∧ (stp c P' m' y a t = stp c P' m' y a u ↔ stp c P m x a t = stp c P m x a u) := by
  obtain ⟨h1, h2⟩ := order_two D D' H H' hA _ ht hu rfl
  obtain ⟨h3, -⟩ := order_two D D' H H' hA _ hu ht rfl
  rcases lt_trichotomy (stp c P m x a t) (stp c P m x a u) with h | h | h
  · have := h1 h; omega
  · have := h2 h; omega
  · have := h3 h; omega

/-- **Equal numbers of large steps before each sweep or jump**, for any lists of steps with equal numbers in each request. -/
theorem same_below (H : H22.Whole c P m x) (hA : Apart c P m x) (H' : H22.Whole c P' m' y) (L L' : S12.Address → List ℕ)
    (hN : ∀ i r, (P1752.reqs c)[i]? = some r → (r.isSweep = true ∨ r.isJump = true) → seg c P m x i r (L r.address) = seg c P' m' y i r (L' r.address)) :
    ∀ (n i : ℕ) (r : MosaicRequest), (P1752.reqs c)[i]? = some r → (r.isSweep = true ∨ r.isJump = true) → (P1752.pieceOf c x P m i r).first = n →
      below (L r.address) (P1752.pieceOf c x P m i r).first = below (L' r.address) (P1752.pieceOf c y P' m' i r).first := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i r hi hr hn
    rcases previous H hA H' hi hr with ⟨h1, h2⟩ | ⟨j, s, hj, hs, ha, h1, h2⟩
    · rw [h1, h2]; simp [below]
    · have h3 := (P1959.cnt_last H.1 hj hs 0 true).1
      have h3' := (P1959.cnt_last H'.1 hj hs 0 true).1
      have h5 := ih _ (by omega) j s hj hs rfl
      have h6 := hN j s hj hs
      rw [← h1, ← h2, ← ha, below_add h3.le, below_add h3'.le, h5]
      exact congrArg _ h6

theorem large_sorted (x : PalmSample) (a : S12.Address) (θ : ℝ) (up : Bool) : (large x a θ up).Pairwise (· < ·) := List.pairwise_lt_range.filter _

/-- The cutoff of a request for a jump. -/
def cutoff : MosaicRequest → ℚ
  | .bridge _ ε | .face _ ε | .chunk _ ε _ _ => ε
  | _ => 0

/-- The rank of a jump counts the large steps before it. -/
theorem rank_below (D : Draft c P m x) {i r} (hi : (requests c)[i]? = some r) (hj : r.isJump = true) :
    m.2[i]?.getD 0 = below (large x r.address (cutoff r * P) (P1923.isUp r)) (P1752.pieceOf c x P m i r).first := by
  have h1 : designatedStep x P (requests c) m r.address i = some _ := P1921.piece_desig (st' D) hi hj
  have h2 : (mosaicJumpIndices x r.address P (cutoff r) (P1923.isUp r))[m.2[i]?.getD 0]? = some (P1752.pieceOf c x P m i r).first := by
    rw [← show _ = some (P1752.pieceOf c x P m i r).first from h1]
    cases r <;> first | (cases hj; done) | (simp [designatedStep, hi, MosaicRequest.address, cutoff, P1923.isUp])
  rw [indices_large, get_iff (large_sorted _ _ _ _)] at h2
  exact h2.2.symm

/-- **The ranks.** -/
theorem rank_two (D : Draft c P m x) (D' : Draft c P' m' y) (H : H22.Whole c P m x) (H' : H22.Whole c P' m' y) (hA : Apart c P m x)
    (hN : ∀ (j : ℕ) (q : MosaicRequest), (requests c)[j]? = some q → q.isJump = true → ∀ i r, (P1752.reqs c)[i]? = some r → (r.isSweep = true ∨ r.isJump = true) →
      seg c P m x i r (large x r.address (cutoff q * P) (P1923.isUp q)) = seg c P' m' y i r (large y r.address (cutoff q * P') (P1923.isUp q))) : m'.2 = m.2 := by
  obtain ⟨l1, z1, -⟩ := D.1.1
  obtain ⟨l2, z2, -⟩ := D'.1.1
  refine List.ext_getElem? fun i => ?_
  rcases hi : (requests c)[i]? with _ | r
  · have h1 : (requests c).length ≤ i := List.getElem?_eq_none_iff.1 hi
    have l1 : m.2.length = (requests c).length := l1
    have l2 : m'.2.length = (requests c).length := l2
    rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  · by_cases hj : r.isJump = true
    · have h1 := rank_below D hi hj
      have h2 := rank_below D' hi hj
      have h3 := same_below H hA H' (fun a => large x a (cutoff r * P) (P1923.isUp r)) (fun a => large y a (cutoff r * P') (P1923.isUp r)) (hN i r hi hj) _ i r hi (.inr hj) rfl
      have hlt : i < (requests c).length := (List.getElem?_eq_some_iff.1 hi).1
      have e1 : m.2[i]? = some (m.2[i]?.getD 0) := by rw [List.getElem?_eq_getElem (show i < m.2.length by rw [l1]; exact hlt)]; rfl
      have e2 : m'.2[i]? = some (m'.2[i]?.getD 0) := by rw [List.getElem?_eq_getElem (show i < m'.2.length by rw [l2]; exact hlt)]; rfl
      rw [e1, e2, h1, h2]
      exact congrArg some h3.symm
    · rw [z1 i r hi (by simpa using hj), z2 i r hi (by simpa using hj)]

/-- **Order, matching and births of the readers.** -/
theorem core_two (hc : c.Separable) (hP : 1 < P) (hP' : 1 < P') (D : Draft c P m x) (D' : Draft c P' m' y) (H : H22.Whole c P m x) (H' : H22.Whole c P' m' y)
    (hA : Apart c P m x) (hA' : Apart c P' m' y) (hs : (H22.layout c P' m' y).map Prod.fst = (H22.layout c P m x).map Prod.fst)
    (hN : ∀ κ ∈ P1923.cutoffs c, ∀ up i r, (P1752.reqs c)[i]? = some r → (r.isSweep = true ∨ r.isJump = true) →
      seg c P m x i r (large x r.address (κ * palmBlue x) up) = seg c P' m' y i r (large y r.address (κ * palmBlue y) up)) : Core c P m x P' m' y := by
  refine ⟨hs, fun a ha => P1923.birth_same H'.1 H.1 ha, fun a ha t u ht hu => (order_iff D D' H H' hA ht hu).1, fun b hb h1 h2 i hi => ?_⟩
  have hb0 : ∀ i κ, κ ∈ P1923.cutoffs c → ∀ up, P1923.sweepBig c P m x i κ up = P1923.sweepBig c P' m' y i κ up := by
    intro i κ hκ up
    rcases hi : (P1752.reqs c)[i]? with _ | r
    · rw [P1960.sweepBig_none hi, P1960.sweepBig_none hi]
    · by_cases hr : r.isSweep = true ∨ r.isJump = true
      · have := hN κ hκ up i r hi hr
        simp only [P1923.sweepBig, hi, indices_large]; exact this
      · push Not at hr
        rw [P1960.other_big hi (by simpa using hr.1) (by simpa using hr.2), P1960.other_big hi (by simpa using hr.1) (by simpa using hr.2)]
  obtain ⟨J, hJ⟩ := P1958.Gap4_of c hc P hP m x H
  have hJ' := P1959.Gap5_of c hc P P' hP hP' m x m' y H hA H' hA' hb0 (fun j κ hκ => by
    refine (P1960.jump_iff H j κ).trans (Iff.trans ?_ (P1960.jump_iff H' j κ).symm)
    simp only [hb0 j κ hκ]) J hJ
  obtain ⟨r, hr, hj, ha, hst⟩ := hJ b hb h1 h2
  obtain ⟨r', hr', -, -, hst'⟩ := hJ' b hb h1 h2
  obtain rfl := Option.some.inj (hr.symm.trans hr')
  rw [hst, hst', first_of D hr hj ha, first_of D' hr hj ha]
  obtain ⟨q, hq⟩ : ∃ q, (requests c)[i]? = some q := ⟨_, List.getElem?_eq_getElem hi⟩
  by_cases hq' : q.isJump = true ∧ q.address = b.dropLast
  · obtain ⟨q1, q2⟩ := hq'
    have e1 : designatedStep x P (requests c) m q.address i = some _ := P1921.piece_desig (st' D) hq q1
    have e2 : designatedStep y P' (requests c) m' q.address i = some _ := P1921.piece_desig (st' D') hq q1
    rw [q2] at e1 e2
    rw [e1, e2, Option.some.injEq, Option.some.injEq]
    have f1 : _ = _ := first_of D hq q1 q2
    have f2 : _ = _ := first_of D' hq q1 q2
    change _ = (P1752.pieceOf c y P' m' i q).first ↔ _ = (P1752.pieceOf c x P m i q).first
    rw [f1, f2]
    exact (order_iff D D' H H' hA (.before hr ha hj) (.before hq q2 q1)).2
  · have e : ∀ (P : ℝ) (m : MosaicMarks) (x : PalmSample), designatedStep x P (requests c) m b.dropLast i = none := fun P m x => by
      cases q <;> simp only [MosaicRequest.isJump, MosaicRequest.address, true_and, Bool.false_eq_true, false_and, not_false_eq_true] at hq' <;>
        simp only [designatedStep, hq] <;> exact ite_eq_right hq'
    rw [e, e]; simp

end CriticalFK.P2014
