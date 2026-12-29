import CriticalFK.P2015Place
import CriticalFK.P1984Swap

/-! P2015. Two charts with one calm key have the same ranks; so the first chart lives at the marks of the second one. -/
noncomputable section
open Set
open scoped Classical BigOperators
namespace CriticalFK.P2015
open I01 P1923
open P1752 (pieceOf reqs)
open P1893 (jumpCutoffs)

variable {c : FiniteChartCode} {P : ℝ} {m m' : MosaicMarks} {x y : PalmSample}

/-- The rank is read from the list of the large steps. -/
theorem desig_read {i : ℕ} {r : MosaicRequest} (hi : (reqs c)[i]? = some r) (hr : r.isJump = true) : ∃ ε ∈ jumpCutoffs c, ∃ f : Bool,
    ∀ (z : PalmSample) (n : MosaicMarks), designatedStep z P (reqs c) n r.address i = (mosaicJumpIndices z r.address P ε f)[n.2[i]?.getD 0]? := by
  have hm := List.mem_of_getElem? hi
  cases r <;> simp [MosaicRequest.isJump] at hr
  · exact ⟨_, ⟨_, hm, .inl ⟨_, .inl rfl⟩⟩, false, fun z n => by simp [designatedStep, hi, MosaicRequest.address]⟩
  · exact ⟨_, ⟨_, hm, .inl ⟨_, .inr rfl⟩⟩, true, fun z n => by simp [designatedStep, hi, MosaicRequest.address]⟩
  · exact ⟨_, ⟨_, hm, .inr ⟨_, _, _, rfl⟩⟩, true, fun z n => by simp [designatedStep, hi, MosaicRequest.address]⟩

namespace Duo
variable (D : Duo c P m x m' y) (hK : P1984.Calm c P (rawChartKey c x P m))
include D

include hK in
/-- **The same steps are large in both charts.** -/
theorem seen {i : ℕ} {r : MosaicRequest} (hi : (reqs c)[i]? = some r) (hr : r.isJump = true) {t : ℕ}
    (ht : t ≤ (pieceOf c x P m i r).first) {e e'} (he : (mosaicTrace x r.address)[t]? = some e)
    (he' : (mosaicTrace y r.address)[t]? = some e') (f : Bool) {ε : ℚ} (hε : ε ∈ jumpCutoffs c) :
    P1921.vis f (ε * P) e.step = P1921.vis f (ε * P) e'.step := by
  have G := P1921.st_of D.left
  have G' := P1921.st_of D.right
  have hj : (∃ q, P1598.InSweep c x P m r.address t q) ∨ P1598.AtJump c x P m r.address t := by
    rcases ht.lt_or_eq with h | h
    · exact G.covered_below _ hi rfl rfl t h
    · exact .inr ⟨i, r, hi, hr, rfl, h.symm⟩
  rcases hj with ⟨q, hq⟩ | ⟨j, s, hj, hs, ha, hf⟩
  · have g1 := (P1598.s_spec q).1
    have g2 := (P1598.s_spec q).2.1
    have f1 : (P1598.sw c x P m q).first = (P1598.sw c y P m' q).first := D.first g1 (.inl g2)
    have f2 : (P1598.sw c x P m q).last = (P1598.sw c y P m' q).last := D.last g1 (.inl g2)
    have hq' : P1598.InSweep c y P m' r.address t q := ⟨hq.1, f1 ▸ hq.2.1, f2 ▸ hq.2.2⟩
    have w1 := P1984.word_at G hq he
    have w2 := P1984.word_at G' hq' he'
    have k1 : (keyWord c (rawChartKey c x P m) q)[t - (P1598.sw c x P m q).first]? = some (S08.forgetStep e.step) := by
      rw [P562.raw_key_word, List.getElem?_map, w1]; rfl
    have k2 : (keyWord c (rawChartKey c y P m') q)[t - (P1598.sw c y P m' q).first]? = some (S08.forgetStep e'.step) := by
      rw [P562.raw_key_word, List.getElem?_map, w2]; rfl
    rw [← D.key, ← f1, k1] at k2
    obtain ⟨z₁, hz₁⟩ := P1921.event_at he
    obtain ⟨z₂, hz₂⟩ := P1921.event_at he'
    rcases P1921.forget_cases (fun _ _ => P1921.runs_pos hz₁) (fun _ _ => P1921.runs_pos hz₂) (Option.some.inj k2) with
      ⟨s, j, q1, q2⟩ | ⟨s, R, R', q1, q2, q3⟩
    · rw [q1, q2]
    · have b1 : |(R.sum : ℝ) - R.length| ≤ P ^ (3/4 : ℝ) := D.left.2.1.1 _ (P1598.sw_mem q) e (P1984.event_mem G hq he) s R q1
      have b2 : |(R'.sum : ℝ) - R'.length| ≤ P ^ (3/4 : ℝ) := D.right.2.1.1 _ (P1598.sw_mem q) e' (P1984.event_mem G' hq' he') s R' q2
      have p1 : 0 < R.length := P1921.runs_pos hz₁ q1
      have key : (ε * P : ℝ) < max (R'.length : ℝ) R'.sum ↔ (ε * P : ℝ) < max (R.length : ℝ) R.sum := by
        rw [← q3] at b2 ⊢
        by_cases h0 : 0 < ε
        · have b3 := hK.jump q q.isLt ε hε h0 _ (List.mem_of_getElem? k1)
          rw [q1] at b3
          simp only [S08.forgetStep, F14.Step.increment, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat] at b3
          exact P1984.counts_near (Real.one_le_rpow D.one.le (by norm_num)) b1 b2 b3
        · have h1 : (ε * P : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast not_lt.1 h0) (by linarith [D.one])
          have h2 : (ε * P : ℝ) < R.length := h1.trans_lt (by exact_mod_cast p1)
          exact ⟨fun _ => lt_max_of_lt_left h2, fun _ => lt_max_of_lt_left h2⟩
      rw [q1, q2]
      simp only [P1921.vis, Nat.cast_max, key]
  · rw [← ha] at he he'
    rw [← hf] at he he'
    have hf' := D.first hj (.inr hs)
    have he' : (mosaicTrace y s.address)[(pieceOf c y P m' j s).first]? = some e' := by rw [← hf']; exact he'
    rcases D.size hj hs he he' with ⟨s1, s2, k, q1, q2⟩ | ⟨s1, s2, R, R', q1, q2, q3, q4⟩
    · rw [q1, q2]; rfl
    · rw [q1, q2]; simp only [P1921.vis, q3, q4]

include hK in
theorem rank {i : ℕ} {r : MosaicRequest} (hi : (reqs c)[i]? = some r) (hr : r.isJump = true) : m.2[i]?.getD 0 = m'.2[i]?.getD 0 := by
  obtain ⟨ε, hε, f, h⟩ := desig_read (P := P) hi hr
  have h1 := P1921.piece_desig (P1921.st_of D.left) hi hr
  have h2 := P1921.piece_desig (P1921.st_of D.right) hi hr
  rw [show designatedStep x P (P1598.rq c) m r.address i = _ from h x m] at h1
  rw [show designatedStep y P (P1598.rq c) m' r.address i = _ from h y m',
    show (P1598.pc c y P m' i r).first = (P1598.pc c x P m i r).first from (D.first hi (.inr hr)).symm] at h2
  have l1 := List.mem_range.1 (List.mem_filter.1 (List.mem_of_getElem? h1)).1
  have l2 := List.mem_range.1 (List.mem_filter.1 (List.mem_of_getElem? h2)).1
  have h3 : (mosaicJumpIndices y r.address P ε f)[m.2[i]?.getD 0]? = some (P1598.pc c x P m i r).first := by
    rw [P1921.indices_eq] at h1 ⊢
    refine P1404.pick_prefix (fun o : Option Bool => o.getD false) ?_ (by rw [List.length_map]; exact l1) h1
    refine List.ext_getElem? fun t => ?_
    rw [List.getElem?_take, List.getElem?_take]
    split_ifs with ht
    · have e1 := List.getElem?_eq_getElem (show t < (mosaicTrace x r.address).length by omega)
      have e2 := List.getElem?_eq_getElem (show t < (mosaicTrace y r.address).length by omega)
      rw [List.getElem?_map, List.getElem?_map, e1, e2, Option.map_some, Option.map_some,
        D.seen hK hi hr (Nat.lt_succ_iff.1 ht) e1 e2 f hε]
    · rfl
  exact ((P1959.get_iff (P1959.sorted _ _ _ _ _) _).1 h3).2.symm.trans ((P1959.get_iff (P1959.sorted _ _ _ _ _) _).1 h2).2

include hK in
/-- **The ranks agree.** -/
theorem ranks : m.2 = m'.2 := by
  obtain ⟨h1, h2, -⟩ := D.left.1.1.1
  obtain ⟨h1', h2', -⟩ := D.right.1.1.1
  have h1 : m.2.length = (reqs c).length := h1
  have h1' : m'.2.length = (reqs c).length := h1'
  refine List.ext_getElem? fun i => ?_
  cases hi : (reqs c)[i]? with
  | none =>
    have := List.getElem?_eq_none_iff.1 hi
    rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  | some r =>
    by_cases hr : r.isJump = true
    · have h3 := D.rank hK hi hr
      have h4 := (List.getElem?_eq_some_iff.1 hi).1
      have l1 : i < m.2.length := by omega
      have l2 : i < m'.2.length := by omega
      rw [List.getElem?_eq_getElem l1, List.getElem?_eq_getElem l2] at h3 ⊢
      exact congrArg some h3
    · rw [h2 i r hi (by simpa using hr), h2' i r hi (by simpa using hr)]

end Duo

theorem respects {u u' : Seeds} {r : List ℕ} (D : Duo c P (u,r) x (u',r) y) : P1752.Respects c x P r u u' := by
  intro i a b lo hi k ha hb
  obtain ⟨g1, g2, g3⟩ := P1752.spot_floor D.right.1 ha hb
  rw [D.spot ha hb]
  exact ⟨g1, g2, fun l hl => (g3 l hl).2.2⟩

/-- **The first chart lives at the marks of the second one**, with all its pieces. -/
theorem Duo.move (D : Duo c P m x m' y) (hK : P1984.Calm c P (rawChartKey c x P m)) (hD : P1893.Draft c P m x) :
    P1893.Draft c P m' x ∧ c.Realized x P m' ∧ rawChartKey c x P m' = rawChartKey c x P m ∧
      finiteMosaicPieces x P c.key.requests m' = finiteMosaicPieces x P c.key.requests m := by
  have hr := D.ranks hK
  obtain ⟨u, r⟩ := m
  obtain ⟨u', r'⟩ := m'
  obtain rfl : r = r' := hr
  have hu := respects D
  have h1 := P1752.realized_same D.left.1 hu
  obtain ⟨h2, h3⟩ := P1752.key_same D.left.1 hu
  have h4 := P1752.pieces_same D.left.1 hu
  obtain ⟨-, d2, ⟨b1, b2, b3, b4⟩, d3⟩ := hD
  obtain ⟨s1, s2⟩ := H22.same_marks (c := c) h4
  exact ⟨⟨h1.1, d2, ⟨h3 b1, s1.2 b2, s2.2 b3, b4⟩, d3⟩, h1, h2, h4⟩

end CriticalFK.P2015
