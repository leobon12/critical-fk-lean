import CriticalFK.P2123Adj
import CriticalFK.P1192Near

/-! P2123: the labels of old slots on a stopped disk, for one sample. A label in the arc has its place on the boundary, the
others are 1; if every old slot carries a label, the extreme labels are the ends of the arc. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2123
open I01 P564 P1192

/-- The lists of one stopped disk, close to the arc of g. The slot a is the active one, E are the old slots. -/
structure Stopped (g : EntryFrame) (δ : ℝ) (L R : List ℕ) (lo n st a : ℕ) : Prop where
  nodupL : L.Nodup
  nodupR : R.Nodup
  strip : Strip L R {u | u ∈ R ∧ u ∈ L} lo n st
  head : L[0]? = some a
  active : a ∈ R → R.idxOf a = lo ∨ R.idxOf a + 1 = lo ∨ R.idxOf a = lo + n
  two : 2 ≤ n
  smallR : 1 / (R.length : ℝ) < δ
  smallL : 1 / (L.length : ℝ) < δ
  low : |(lo : ℝ) / R.length - g.lo| < δ
  high : |((lo + n : ℕ) : ℝ) / R.length - g.hi| < δ
  start : |(st : ℝ) / L.length - g.start| < δ
  slope : |(R.length : ℝ) / L.length - g.slope| < δ

variable {g : EntryFrame} {δ ε : ℝ} {L R : List ℕ} {lo n st a : ℕ}

namespace Stopped
variable (S : Stopped g δ L R lo n st a)
include S

theorem posR : (0 : ℝ) < R.length := by have := S.strip.rim_le; have := S.two; exact_mod_cast (by omega : 0 < R.length)
theorem posL : (0 : ℝ) < L.length := by have := S.strip.len_le; have := S.two; exact_mod_cast (by omega : 0 < L.length)

/-- Where a slot of the arc stands. -/
theorem inside {t : ℕ} (h1 : lo ≤ R.idxOf t) (h2 : R.idxOf t < lo + n) : t ∈ L ∧ L.idxOf t = st + (R.idxOf t - lo) := by
  have h3 := S.strip.len_le
  have hlt : st + (R.idxOf t - lo) < L.length := by omega
  have hget := List.getElem?_eq_getElem hlt
  have h4 := S.strip.idx (R.idxOf t - lo) _ (by omega) hget
  have h6 := S.strip.rim_le
  have h7 : L[st + (R.idxOf t - lo)] ∈ R := List.idxOf_lt_length_iff.1 (by omega)
  have h5 : L[st + (R.idxOf t - lo)] = t := (List.idxOf_inj h7).1 (by omega)
  refine ⟨h5 ▸ List.getElem_mem hlt, ?_⟩
  conv_lhs => rw [← h5]
  exact S.nodupL.idxOf_getElem _ hlt

/-- An old slot on the disk which is not active is in the arc. -/
theorem place {t : ℕ} (ht : t ∈ R) (hL : t ∈ L) (h0 : 0 < L.idxOf t) : st ≤ L.idxOf t ∧ L.idxOf t < st + n ∧ R.idxOf t = lo + (L.idxOf t - st) := by
  have h1 := List.getElem?_idxOf hL
  obtain ⟨h2, h3⟩ := (S.strip.mem _ t h0 h1).1 ⟨ht, hL⟩
  exact ⟨h2, h3, S.strip.idx _ t (by omega) (by rw [show st + (L.idxOf t - st) = L.idxOf t by omega]; exact h1)⟩

theorem place_real {t : ℕ} (h1 : lo ≤ R.idxOf t) : ((st + (R.idxOf t - lo) : ℕ) : ℝ) / L.length =
    st / L.length + (R.length : ℝ) / L.length * ((R.idxOf t : ℝ) / R.length - lo / R.length) := by
  have := S.posR; have := S.posL
  rw [Nat.cast_add, Nat.cast_sub h1]
  field_simp

/-- **The labels.** -/
theorem label (hg : g.Arc) (hδ : (3 + 2 * g.slope) * δ ≤ ε) {t : ℕ} (ht : t ∈ R)
    (h1 : ε ≤ |(R.idxOf t : ℝ) / R.length - g.lo|) (h2 : ε ≤ |(R.idxOf t : ℝ) / R.length - g.hi|) :
    LabelNear ε (.inr ((L.idxOf t : ℝ) / L.length)) (.inr (g.place ((R.idxOf t : ℝ) / R.length))) := by
  have pR := S.posR; have pL := S.posL
  have hs : 0 < g.slope := hg.2.2.2.2.1
  have hδ0 : 0 < δ := (abs_nonneg _).trans_lt S.low
  have hsδ : 0 < g.slope * δ := mul_pos hs hδ0
  obtain ⟨l1, l2⟩ := abs_lt.1 S.low
  obtain ⟨k1, k2⟩ := abs_lt.1 S.high
  obtain ⟨a1, a2⟩ := abs_lt.1 S.start
  obtain ⟨w1, w2⟩ := abs_lt.1 S.slope
  have hR1 : (R.idxOf t : ℝ) / R.length ≤ 1 := by
    rw [div_le_one pR]; exact_mod_cast List.idxOf_le_length
  by_cases hin : lo ≤ R.idxOf t ∧ R.idxOf t < lo + n
  · obtain ⟨i1, i2⟩ := S.inside hin.1 hin.2
    have hplt := List.idxOf_lt_length_of_mem i1
    have b1 : (lo : ℝ) / R.length ≤ (R.idxOf t : ℝ) / R.length := div_le_div_of_nonneg_right (by exact_mod_cast hin.1) pR.le
    have b2 : (R.idxOf t : ℝ) / R.length < ((lo + n : ℕ) : ℝ) / R.length := div_lt_div_of_pos_right (by exact_mod_cast hin.2) pR
    have b0 : 0 ≤ (lo : ℝ) / R.length := by positivity
    have hval := S.place_real hin.1
    rw [← i2] at hval
    set u := (R.idxOf t : ℝ) / R.length
    have c1 : g.lo < u := by
      rcases le_abs.1 h1 with h | h <;> nlinarith
    have c2 : u < g.hi := by
      rcases le_abs.1 h2 with h | h <;> nlinarith
    have hpl : g.place u = g.start + g.slope * (u - g.lo) := by rw [EntryFrame.place, ite_eq_left ⟨c1, c2⟩]
    refine ⟨?_, ?_, ?_⟩
    · rw [hval, hpl]
      have e1 : (st : ℝ) / L.length + (R.length : ℝ) / L.length * (u - lo / R.length) - (g.start + g.slope * (u - g.lo)) =
          ((st : ℝ) / L.length - g.start) + ((R.length : ℝ) / L.length - g.slope) * (u - lo / R.length) - g.slope * ((lo : ℝ) / R.length - g.lo) := by ring
      rw [e1, abs_lt]
      have d0 : 0 ≤ u - lo / R.length := by linarith
      have d1 : u - lo / R.length ≤ 1 := by linarith
      constructor <;> nlinarith
    · rw [div_le_one pL]; exact_mod_cast hplt.le
    · refine iff_of_false (fun h => ?_) (ne_of_lt (place_lt hg ⟨c1, c2⟩))
      rw [div_eq_one_iff_eq pL.ne'] at h
      exact hplt.ne (by exact_mod_cast h)
  · have hout : g.place ((R.idxOf t : ℝ) / R.length) = 1 := by
      rw [EntryFrame.place, ite_eq_right]
      rintro ⟨c1, c2⟩
      rcases not_and_or.1 hin with h | h
      · have b1 : (R.idxOf t : ℝ) / R.length < (lo : ℝ) / R.length := div_lt_div_of_pos_right (by exact_mod_cast not_le.1 h) pR
        rcases le_abs.1 h1 with h | h <;> nlinarith
      · have b2 : ((lo + n : ℕ) : ℝ) / R.length ≤ (R.idxOf t : ℝ) / R.length := div_le_div_of_nonneg_right (by exact_mod_cast not_lt.1 h) pR.le
        rcases le_abs.1 h2 with h | h <;> nlinarith
    by_cases hL : t ∈ L
    · exfalso
      by_cases h0 : 0 < L.idxOf t
      · obtain ⟨q1, q2, q3⟩ := S.place ht hL h0
        exact hin ⟨by omega, by omega⟩
      · have hta : t = a := by
          have := List.getElem?_idxOf hL
          rw [show L.idxOf t = 0 by omega, S.head] at this
          exact (Option.some.inj this).symm
        subst hta
        have hsmall := S.smallR
        have h1R : 0 < 1 / (R.length : ℝ) := by positivity
        rcases S.active ht with h | h | h
        · rw [h] at h1
          have := S.low
          nlinarith
        · have e : (R.idxOf t : ℝ) / R.length = lo / R.length - 1 / R.length := by rw [← h]; push_cast; ring
          rw [e] at h1
          have : |(lo : ℝ) / R.length - 1 / R.length - g.lo| < 2 * δ := by rw [abs_lt]; constructor <;> linarith
          nlinarith
        · rw [h] at h2
          have := S.high
          nlinarith
    · rw [List.idxOf_eq_length hL, div_self pL.ne', hout]
      have hε : 0 < ε := by linarith [(le_of_eq (by ring) : 3 * δ + 2 * (g.slope * δ) ≤ (3 + 2 * g.slope) * δ)]
      change |(1 : ℝ) - 1| < ε ∧ (1 : ℝ) ≤ 1 ∧ ((1 : ℝ) = 1 ↔ (1 : ℝ) = 1)
      exact ⟨by rw [sub_self, abs_zero]; exact hε, le_refl _, Iff.rfl⟩

/-- **The extreme labels**, on the boundary. -/
theorem extreme_place {T : ℕ → ℕ} (hT : ∀ k, T k ∈ R) (hall : ∀ t ∈ R, ∃ k, T k = t) :
    |(⨅ k, P1192.lowLabel (.inr ((L.idxOf (T k) : ℝ) / L.length))) - (st : ℝ) / L.length| ≤ 1 / L.length ∧
      |(⨆ k, labelOr 0 (.inr ((L.idxOf (T k) : ℝ) / L.length))) - ((st + n : ℕ) : ℝ) / L.length| ≤ 1 / L.length := by
  have pL := S.posL
  have hn := S.two
  have s1 := S.strip.len_le
  have s2 := S.strip.rim_le
  -- a label at a place of the arc
  have hit : ∀ i, st ≤ i → i < st + n → ∃ k, L.idxOf (T k) = i := fun i i1 i2 => by
    have hlt : lo + (i - st) < R.length := by omega
    obtain ⟨k, hk⟩ := hall _ (List.getElem_mem hlt)
    have h1 : R.idxOf (T k) = lo + (i - st) := by rw [hk]; exact S.nodupR.idxOf_getElem _ hlt
    exact ⟨k, by rw [(S.inside (by omega) (by omega)).2]; omega⟩
  -- all labels
  have cases3 : ∀ k, (L.idxOf (T k) = L.length) ∨ L.idxOf (T k) = 0 ∨ (0 < L.idxOf (T k) ∧ st ≤ L.idxOf (T k) ∧ L.idxOf (T k) < st + n) := fun k => by
    by_cases hL : T k ∈ L
    · by_cases h0 : 0 < L.idxOf (T k)
      · obtain ⟨q1, q2, -⟩ := S.place (hT k) hL h0
        exact .inr (.inr ⟨h0, q1, q2⟩)
      · exact .inr (.inl (by omega))
    · exact .inl (List.idxOf_eq_length hL)
  have val : ∀ i : ℕ, 0 < i → i < L.length → P1192.lowLabel (.inr ((i : ℝ) / L.length)) = i / L.length ∧ labelOr 0 (.inr ((i : ℝ) / L.length)) = i / L.length := fun i i1 i2 => by
    have q1 : (0 : ℝ) < i / L.length := div_pos (by exact_mod_cast i1) pL
    have q2 : (i : ℝ) / L.length < 1 := (div_lt_one pL).2 (by exact_mod_cast i2)
    exact ⟨by simp only [P1192.lowLabel, q1, q2, and_self, ite_true], by simp only [labelOr, q2, ite_true]⟩
  have hst : (st : ℝ) / L.length ≤ 1 := (div_le_one pL).2 (by exact_mod_cast (by omega : st ≤ L.length))
  have h0 : (0 : ℝ) ≤ ((st + n : ℕ) : ℝ) / L.length := div_nonneg (Nat.cast_nonneg _) pL.le
  have l0 : P1192.lowLabel (.inr (0 : ℝ)) = 1 ∧ P1192.lowLabel (.inr (1 : ℝ)) = 1 ∧ labelOr 0 (.inr (0 : ℝ)) = 0 ∧ labelOr 0 (.inr (1 : ℝ)) = 0 := by
    simp [P1192.lowLabel, labelOr]
  have low : ∀ k, (st : ℝ) / L.length ≤ P1192.lowLabel (.inr ((L.idxOf (T k) : ℝ) / L.length)) := fun k => by
    rcases cases3 k with h | h | ⟨h1, h2, h3⟩
    · rw [h, div_self pL.ne', l0.2.1]; exact hst
    · rw [h, Nat.cast_zero, zero_div, l0.1]; exact hst
    · rw [(val _ h1 (by omega)).1]
      exact div_le_div_of_nonneg_right (by exact_mod_cast h2) pL.le
  have high : ∀ k, labelOr 0 (.inr ((L.idxOf (T k) : ℝ) / L.length)) ≤ ((st + n : ℕ) : ℝ) / L.length := fun k => by
    rcases cases3 k with h | h | ⟨h1, h2, h3⟩
    · rw [h, div_self pL.ne', l0.2.2.2]; exact h0
    · rw [h, Nat.cast_zero, zero_div, l0.2.2.1]; exact h0
    · rw [(val _ h1 (by omega)).2]
      exact div_le_div_of_nonneg_right (by exact_mod_cast h3.le) pL.le
  obtain ⟨i, hi⟩ := hit (max st 1) (by omega) (by omega)
  obtain ⟨i', hi'⟩ := hit (st + n - 1) (by omega) (by omega)
  have inf1 := le_ciInf low
  have inf2 : (⨅ k, P1192.lowLabel (.inr ((L.idxOf (T k) : ℝ) / L.length))) ≤ ((max st 1 : ℕ) : ℝ) / L.length := by
    refine (ciInf_le ⟨_, forall_mem_range.2 low⟩ i).trans (le_of_eq ?_)
    rw [hi, (val _ (by omega) (by omega)).1]
  have sup1 := ciSup_le high
  have sup2 : ((st + n - 1 : ℕ) : ℝ) / L.length ≤ ⨆ k, labelOr 0 (.inr ((L.idxOf (T k) : ℝ) / L.length)) := by
    refine le_trans (le_of_eq ?_) (le_ciSup ⟨_, forall_mem_range.2 high⟩ i')
    rw [hi', (val _ (by omega) (by omega)).2]
  have e1 : ((max st 1 : ℕ) : ℝ) / L.length ≤ st / L.length + 1 / L.length := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : max st 1 ≤ st + 1)) pL.le
  have e2 : ((st + n - 1 : ℕ) : ℝ) / L.length = ((st + n : ℕ) : ℝ) / L.length - 1 / L.length := by
    rw [Nat.cast_sub (by omega), sub_div]; simp
  rw [e2] at sup2
  have : (0 : ℝ) ≤ 1 / L.length := by positivity
  exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩

/-- **The extreme labels.** -/
theorem extreme (hg : g.Arc) (hδ : (3 + 2 * g.slope) * δ ≤ ε) {T : ℕ → ℕ} (hT : ∀ k, T k ∈ R) (hall : ∀ t ∈ R, ∃ k, T k = t) :
    |(⨅ k, P1192.lowLabel (.inr ((L.idxOf (T k) : ℝ) / L.length))) - g.start| < ε ∧
      |(⨆ k, labelOr 0 (.inr ((L.idxOf (T k) : ℝ) / L.length))) - g.stop| < ε := by
  have pR := S.posR; have pL := S.posL
  have hs : 0 < g.slope := hg.2.2.2.2.1
  have hδ0 : 0 < δ := (abs_nonneg _).trans_lt S.low
  have hsδ : 0 < g.slope * δ := mul_pos hs hδ0
  have hδ' : 3 * δ + 2 * (g.slope * δ) ≤ ε := (le_of_eq (by ring)).trans hδ
  obtain ⟨c1, c2⟩ := S.extreme_place hT hall
  have hsm := S.smallL
  have e3 : ((st + n : ℕ) : ℝ) / L.length = st / L.length + (R.length : ℝ) / L.length * (((lo + n : ℕ) : ℝ) / R.length - lo / R.length) := by
    push_cast; field_simp; ring
  rw [e3] at c2
  have f1 : ((lo + n : ℕ) : ℝ) / R.length ≤ 1 := (div_le_one pR).2 (by exact_mod_cast S.strip.rim_le)
  have f2 : (0 : ℝ) ≤ lo / R.length := by positivity
  have f3 : (lo : ℝ) / R.length ≤ ((lo + n : ℕ) : ℝ) / R.length := div_le_div_of_nonneg_right (by exact_mod_cast (by omega : lo ≤ lo + n)) pR.le
  have g1 := S.low; have g2 := S.high; have g3 := S.start; have g4 := S.slope
  generalize (⨅ k, P1192.lowLabel (.inr ((L.idxOf (T k) : ℝ) / L.length))) = I at *
  generalize (⨆ k, labelOr 0 (.inr ((L.idxOf (T k) : ℝ) / L.length))) = J at *
  generalize (lo : ℝ) / R.length = l' at *
  generalize ((lo + n : ℕ) : ℝ) / R.length = h' at *
  generalize (R.length : ℝ) / L.length = w' at *
  generalize (st : ℝ) / L.length = s' at *
  generalize 1 / (L.length : ℝ) = o at *
  have e4 : |(w' - g.slope) * (h' - l')| ≤ δ := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.2 f3)]
    have f4 : h' - l' ≤ 1 := by linarith
    exact (mul_le_mul g4.le f4 (sub_nonneg.2 f3) hδ0.le).trans (by rw [mul_one])
  have e5 : |g.slope * ((h' - g.hi) - (l' - g.lo))| ≤ 2 * (g.slope * δ) := by
    rw [abs_mul, abs_of_pos hs]
    refine (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add g2.le g1.le)) hs.le).trans (le_of_eq (by ring))
  have e6 : w' * (h' - l') - g.slope * (g.hi - g.lo) = (w' - g.slope) * (h' - l') + g.slope * ((h' - g.hi) - (l' - g.lo)) := by ring
  obtain ⟨a1, a2⟩ := abs_lt.1 g3
  obtain ⟨m1, m2⟩ := abs_le.1 e4
  obtain ⟨m3, m4⟩ := abs_le.1 e5
  obtain ⟨m5, m6⟩ := abs_le.1 c1
  obtain ⟨m7, m8⟩ := abs_le.1 c2
  constructor
  · rw [abs_lt]; constructor <;> linarith
  · rw [EntryFrame.stop, abs_lt]; constructor <;> linarith

end Stopped
end CriticalFK.P2123
#print axioms CriticalFK.P2123.Stopped.label
#print axioms CriticalFK.P2123.Stopped.extreme
