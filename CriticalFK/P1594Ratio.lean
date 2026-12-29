import CriticalFK.P1594Step

/-! P1594: among the steps with a large ring, those whose ring has a slice with a large difference between
inner and outer count are rare, whatever the current side lengths are. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1594
open F14 S08

/-- A ring with sizes comparable to `P`, one slice of which has a difference of more than `x √P`. -/
def SliceBad (K x P : ℝ) (lo hi : ℕ → ℕ) (r : List ℕ) : Prop :=
  (r.length : ℝ) ≤ K * P ∧ P / K ≤ r.length ∧ P / K ≤ r.sum ∧
    x * Real.sqrt P < |((((r.drop (lo r.length)).take (hi r.length - lo r.length)).sum : ℕ) : ℝ) -
      ((hi r.length - lo r.length : ℕ) : ℝ)|

def BadStep (K x P : ℝ) (lo hi : ℕ → ℕ) : Step → Prop
  | .bridge _ _ => False
  | .face _ r => SliceBad K x P lo hi r

theorem bad_total {K x P : ℝ} (hK : 1 ≤ K) (hx : 0 < x) (hP : 1 ≤ P) {lo hi : ℕ → ℕ}
    (h : ∀ n, lo n ≤ hi n ∧ hi n ≤ n) :
    (∑' r : List ℕ, if SliceBad K x P lo hi r then (1 / 2 : ℝ≥0∞) ^ (r.length + r.sum) else 0) ≤
      ENNReal.ofReal (4 * K ^ 2 * P / x ^ 2) := by
  rw [← P163.tsum_by_length]
  have h1 : ∀ k : ℕ, (∑' r : List ℕ, if r.length = k then
        (if SliceBad K x P lo hi r then (1 / 2 : ℝ≥0∞) ^ (r.length + r.sum) else 0) else 0) ≤
      if k ∈ Finset.range (⌊K * P⌋₊ + 1) then ENNReal.ofReal (2 * K / x ^ 2) else 0 := by
    intro k
    have h2 : (∑' r : List ℕ, if r.length = k then
        (if SliceBad K x P lo hi r then (1 / 2 : ℝ≥0∞) ^ (r.length + r.sum) else 0) else 0) =
        P161.lenSum k fun r => if SliceBad K x P lo hi r then (1 / 2 : ℝ≥0∞) ^ (r.length + r.sum) else 0 := rfl
    rw [h2]
    by_cases hk : (k : ℝ) ≤ K * P
    · rw [ite_eq_left (Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor hk)))]
      have hs : 0 < x * Real.sqrt P := by have := Real.sqrt_pos.2 (show 0 < P by linarith); positivity
      refine le_trans (P161.lenSum_mono fun r hr => ?_) ((slice_tail (h k).1 (h k).2 hs).trans
        (ENNReal.ofReal_le_ofReal ?_))
      · by_cases hb : SliceBad K x P lo hi r
        · rw [ite_eq_left hb]
          have h3 := hb.2.2.2
          rw [hr] at h3
          rw [ite_eq_left h3, hr]
        · rw [ite_eq_right hb]; exact zero_le
      · rw [mul_pow, Real.sq_sqrt (by linarith), div_le_div_iff₀ (by positivity) (by positivity)]
        calc 2 * (k : ℝ) * x ^ 2 ≤ 2 * (K * P) * x ^ 2 := by gcongr
          _ = _ := by ring
    · rw [show (P161.lenSum k fun r => if SliceBad K x P lo hi r then (1 / 2 : ℝ≥0∞) ^ (r.length + r.sum) else 0) =
        P161.lenSum k fun _ => 0 from P161.lenSum_congr fun r hr => ite_eq_right fun hb => hk (hr ▸ hb.1)]
      simp [P161.lenSum]
  refine (ENNReal.tsum_le_tsum h1).trans ?_
  rw [tsum_eq_sum (s := Finset.range (⌊K * P⌋₊ + 1)) fun k hk => ite_eq_right hk, Finset.sum_ite_mem,
    Finset.inter_self, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h4 : ((⌊K * P⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * (K * P) := by
    have := Nat.floor_le (show 0 ≤ K * P by positivity)
    push_cast; nlinarith
  calc _ ≤ 2 * (K * P) * (2 * K / x ^ 2) := by gcongr
    _ = _ := by ring

theorem good_total {n : ℕ} (hn : 0 < n) : ENNReal.ofReal (n / 2) ≤
    ∑' r : List ℕ, if n < r.length ∧ r.length ≤ 2 * n ∧ r.sum ≤ 2 * r.length then
      (1 / 2 : ℝ≥0∞) ^ (r.length + r.sum) else 0 := by
  rw [← P163.tsum_by_length]
  refine le_trans ?_ (ENNReal.sum_le_tsum (Finset.Ioc n (2 * n)))
  have h : ∀ k ∈ Finset.Ioc n (2 * n), (1 / 2 : ℝ≥0∞) ≤ ∑' r : List ℕ, if r.length = k then
      (if n < r.length ∧ r.length ≤ 2 * n ∧ r.sum ≤ 2 * r.length then
      (1 / 2 : ℝ≥0∞) ^ (r.length + r.sum) else 0) else 0 := by
    intro k hk
    have hk' := Finset.mem_Ioc.1 hk
    refine (sum_low k (by omega)).trans (P161.lenSum_mono fun r hr => ?_)
    subst hr
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd ⟨hk'.1, hk'.2, h1⟩ h2
    all_goals exact zero_le
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum h)
  rw [Finset.sum_const, Nat.card_Ioc, show 2 * n - n = n by omega, nsmul_eq_mul,
    ENNReal.ofReal_div_of_pos (by norm_num)]
  simp [div_eq_mul_inv]

theorem half_real (j : ℕ) : (1 / 2 : ℝ≥0∞) ^ j = ENNReal.ofReal ((1 / 2 : ℝ) ^ j) := by
  rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num)]; simp

theorem bad_le {K ε : ℝ} (hK : 1 ≤ K) (hε : 0 < ε) : ∃ A P₀ : ℝ, 0 < A ∧ 1 ≤ P₀ ∧ ∀ P ≥ P₀, ∀ x > 0,
    ∀ lo hi : ℕ → ℕ, (∀ n, lo n ≤ hi n ∧ hi n ≤ n) → ∀ b : SideLengths,
      (∑' a, if BadStep K x P lo hi a then peelStepMass b a else 0) ≤ ENNReal.ofReal (A / x ^ 2) *
        ∑' a, if P1664.big (ε * P) true (some a) = true then peelStepMass b a else 0 := by
  obtain ⟨C, hC, hf⟩ := f_ratio
  have hfp : ∀ p, 0 < S03.f p := P161.f_pos P488.recursion
  have hcs := P75.cStar_pos
  set M : ℝ := 4 * ε * K + 2 with hM
  have hM1 : 1 ≤ M := by have : 0 < ε * K := by positivity
                         rw [hM]; nlinarith
  refine ⟨16 * C ^ 4 * M ^ 4 * K ^ 2 / ε, max 1 (2 / ε), by positivity, le_max_left _ _,
    fun P hP x hx lo hi hl b => ?_⟩
  have hP1 : 1 ≤ P := (le_max_left _ _).trans hP
  have hP2 : 2 ≤ ε * P := by
    have := (le_max_right _ _).trans hP
    rw [div_le_iff₀ hε] at this; linarith
  set n := ⌊ε * P⌋₊ with hn
  have hn1 : (n : ℝ) ≤ ε * P := Nat.floor_le (by positivity)
  have hn2 : ε * P < n + 1 := Nat.lt_floor_add_one _
  have hn0 : 0 < n := Nat.floor_pos.2 (by linarith)
  set p := b.perimeter
  have hp2 : 2 ≤ p := by show 2 ≤ b.left + b.right + 2; omega
  set U : ℝ := S03.cStar⁻¹ ^ 2 * S03.f (p + 2 * n) / S03.f p * S03.f (4 * n) with hU
  have hfpp := hfp p
  have hU0 : 0 < U := by have := hfp (p + 2 * n); have := hfp (4 * n); positivity
  set q := ENNReal.ofReal (16 * C ^ 4 * M ^ 4 * K ^ 2 / ε / x ^ 2)
  have hside : ∀ s, (∑' r, if SliceBad K x P lo hi r then peelStepMass b (.face s r) else 0) ≤
      q * ∑' r : List ℕ, if P1664.big (ε * P) true (some (.face s r)) = true then peelStepMass b (.face s r) else 0 := by
    intro s
    have h1 : (∑' r, if SliceBad K x P lo hi r then peelStepMass b (.face s r) else 0) ≤
        ENNReal.ofReal (C ^ 2 * M ^ 4 * U) * ENNReal.ofReal (4 * K ^ 2 * P / x ^ 2) := by
      refine le_trans ?_ (mul_le_mul_right (bad_total hK hx hP1 hl) _)
      rw [← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun r => ?_
      split_ifs with hr
      · rw [P488.face_mass]
        split_ifs with h
        · rw [half_real, ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hl1 : (1 : ℝ) ≤ r.length := by exact_mod_cast h.1
          have h5 := hr.2.1
          have h6 := hr.2.2.1
          rw [div_le_iff₀ (by linarith)] at h5 h6
          have h7 : ε * P ≤ ε * K * r.length := by nlinarith
          have h8 : ε * P ≤ ε * K * r.sum := by nlinarith
          have hεK : 0 < ε * K := by positivity
          have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp2
          have e1 : ((p + r.length - 2 : ℕ) : ℝ) = p + r.length - 2 := by
            rw [Nat.cast_sub (by omega)]; push_cast; ring
          have h2 := hf M (p + r.length - 2) (p + 2 * n) hM1 (by
            rw [e1]; push_cast; rw [hM]
            nlinarith [mul_nonneg hεK.le (show (0 : ℝ) ≤ p - 1 by linarith)])
          have h3 := hf M r.sum (4 * n) hM1 (by
            rw [Nat.cast_mul, Nat.cast_ofNat, hM]
            nlinarith [Nat.cast_nonneg (α := ℝ) r.sum])
          have h4 := hfp (p + r.length - 2)
          have h9 := hfp r.sum
          have h10 := hfp (p + 2 * n)
          calc _ ≤ S03.cStar⁻¹ ^ 2 * (C * M ^ 2 * S03.f (p + 2 * n)) / S03.f p *
                ((1 / 2 : ℝ) ^ (r.length + r.sum) * (C * M ^ 2 * S03.f (4 * n))) := by gcongr
            _ = _ := by rw [hU]; ring
        · exact zero_le
      · simp
    have h2 : ENNReal.ofReal (U / C ^ 2) * ENNReal.ofReal (n / 2) ≤
        ∑' r : List ℕ, if P1664.big (ε * P) true (some (.face s r)) = true then peelStepMass b (.face s r) else 0 := by
      refine (mul_le_mul_right (good_total hn0) _).trans ?_
      rw [← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun r => ?_
      by_cases hr : n < r.length ∧ r.length ≤ 2 * n ∧ r.sum ≤ 2 * r.length
      · have hb : P1664.big (ε * P) true (some (.face s r)) = true := by
          have h3 : ε * P < r.length := hn2.trans_le (by exact_mod_cast hr.1)
          have h4 : ε * P < max r.length r.sum := h3.trans_le (by exact_mod_cast le_max_left _ _)
          simp only [P1664.big, true_and, decide_eq_true_eq]
          exact h4
        rw [ite_eq_left hr, ite_eq_left hb, P488.face_mass, ite_eq_left ⟨by omega, by omega⟩, half_real,
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h2 := hf 1 (p + 2 * n) (p + r.length - 2) le_rfl (by
          rw [one_mul]; exact_mod_cast (show p + r.length - 2 + 1 ≤ p + 2 * n + 1 by omega))
        have h3 := hf 1 (4 * n) r.sum le_rfl (by
          rw [one_mul]; exact_mod_cast (show r.sum + 1 ≤ 4 * n + 1 by omega))
        rw [one_pow, mul_one] at h2 h3
        have h4 := hfp (p + r.length - 2)
        have h9 := hfp r.sum
        have h10 := hfp (4 * n)
        have h11 := hfp (p + 2 * n)
        calc U / C ^ 2 * (1 / 2 : ℝ) ^ (r.length + r.sum) ≤ S03.cStar⁻¹ ^ 2 * (C * S03.f (p + r.length - 2)) / S03.f p *
              (C * S03.f r.sum) / C ^ 2 * (1 / 2 : ℝ) ^ (r.length + r.sum) := by rw [hU]; gcongr
          _ = S03.cStar⁻¹ ^ 2 * S03.f (p + r.length - 2) / S03.f p *
              ((1 / 2 : ℝ) ^ (r.length + r.sum) * S03.f r.sum) := by field_simp
      · rw [ite_eq_right hr, mul_zero]; exact zero_le
    refine h1.trans (le_trans ?_ (mul_le_mul_right h2 _))
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : ε * P / 2 ≤ n := by linarith
    calc C ^ 2 * M ^ 4 * U * (4 * K ^ 2 * P / x ^ 2) =
          16 * C ^ 4 * M ^ 4 * K ^ 2 / ε / x ^ 2 * (U / C ^ 2 * (ε * P / 2 / 2)) := by field_simp; ring
      _ ≤ _ := by gcongr
  have z : ∀ (S : Step → Prop) [DecidablePred S] (_ : ∀ s j, ¬ S (.bridge s j)), (∑' a, if S a then peelStepMass b a else 0) =
      (∑' r, if S (.face .left r) then peelStepMass b (.face .left r) else 0) +
        ∑' r, if S (.face .right r) then peelStepMass b (.face .right r) else 0 := by
    intro S _ hS
    rw [P160.tsum_step]
    simp only [hS, ite_false, tsum_zero, zero_add]
  rw [z (BadStep K x P lo hi) fun s j h => h, z (fun a => P1664.big (ε * P) true (some a) = true) (fun s j => by simp [P1664.big]), mul_add]
  exact add_le_add (hside _) (hside _)

end CriticalFK.P1594
