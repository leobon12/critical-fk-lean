import Mathlib

/-! The sums `∑ (log j / j²) (1 - cos (j v))` and `∑_{j v > 1} log j / j²` for small `v`. -/

noncomputable section
open Set Filter Topology Asymptotics
open Real (sqrt log cos sin)
namespace CriticalFK.P34

/-- The weight of the logarithmic Cauchy tail. -/
def lw (j : ℕ) : ℝ := log j / (j : ℝ) ^ 2

/-- The gauge `v log (1/v)`. -/
def lV (v : ℝ) : ℝ := v * -log v

lemma lw_nonneg (j : ℕ) : 0 ≤ lw j := div_nonneg (Real.log_natCast_nonneg j) (by positivity)

lemma cos_sum {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 2 * Real.pi) :
    HasSum (fun j : ℕ => (1 - cos (j * v)) / (j : ℝ) ^ 2) (Real.pi * v / 2 - v ^ 2 / 4) := by
  have hπ := Real.pi_pos
  have hx : v / (2 * Real.pi) ∈ Icc (0 : ℝ) 1 := ⟨by positivity, by rwa [div_le_one (by positivity)]⟩
  have h2 := hasSum_one_div_nat_pow_mul_cos one_ne_zero hx
  have hB : (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * 1))).eval
      (v / (2 * Real.pi)) = (v / (2 * Real.pi)) ^ 2 - v / (2 * Real.pi) + 1 / 6 := by
    simp only [Polynomial.bernoulli, Finset.sum_range_succ, Finset.sum_range_zero,
      Polynomial.map_add, Polynomial.map_monomial, Polynomial.eval_add, Polynomial.eval_monomial,
      bernoulli_two, bernoulli_one, bernoulli_zero, mul_one, zero_add]
    norm_num [Nat.choose]
    ring
  rw [hB] at h2
  have h3 := hasSum_zeta_two.sub h2
  convert! h3 using 1
  · funext j
    have : 2 * Real.pi * j * (v / (2 * Real.pi)) = j * v := by field_simp
    rw [this]; ring
  · norm_num [Nat.factorial]; field_simp; ring

lemma abs_log_ge {x : ℝ} (hx : 1 ≤ x) : |log x| ≤ 2 * sqrt x := by
  rw [abs_of_nonneg (Real.log_nonneg hx)]
  have := Real.log_le_rpow_div (x := x) (ε := 1 / 2) (by linarith) (by norm_num)
  rw [← Real.sqrt_eq_rpow] at this
  linarith

lemma abs_log_le {x : ℝ} (h0 : 0 < x) (hx : x ≤ 1) : |log x| ≤ 2 / sqrt x := by
  have := abs_log_ge (x := x⁻¹) (one_le_inv₀ h0 |>.2 hx)
  rwa [Real.log_inv, abs_neg, Real.sqrt_inv, ← div_eq_mul_inv] at this

/-- The part `j v ≤ 1`. -/
def headT (v : ℝ) (j : ℕ) : ℝ := if 1 ≤ j ∧ j * v ≤ 1 then 1 / sqrt j else 0
/-- The part `j v > 1`. -/
def tailT (v : ℝ) (j : ℕ) : ℝ := if 1 < j * v then 1 / (j * sqrt j) else 0

lemma headT_nonneg (v : ℝ) (j : ℕ) : 0 ≤ headT v j := by unfold headT; split_ifs <;> positivity
lemma tailT_nonneg (v : ℝ) (j : ℕ) : 0 ≤ tailT v j := by unfold tailT; split_ifs <;> positivity

lemma headT_sum {v : ℝ} (hv : 0 < v) (n : ℕ) :
    ∑ j ∈ Finset.range n, headT v j ≤ 2 / sqrt v := by
  have key : ∀ n : ℕ, ∑ j ∈ Finset.range (n + 1), headT v j ≤ 2 * min (sqrt n) (1 / sqrt v) := by
    intro n
    induction n with
    | zero => simp [headT]
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hmono : sqrt n ≤ sqrt ((n + 1 : ℕ) : ℝ) := Real.sqrt_le_sqrt (by push_cast; linarith)
      by_cases h : ((n + 1 : ℕ) : ℝ) * v ≤ 1
      · have e : headT v (n + 1) = 1 / sqrt ((n + 1 : ℕ) : ℝ) := if_pos ⟨by omega, h⟩
        have h2 : sqrt ((n + 1 : ℕ) : ℝ) ≤ 1 / sqrt v := by
          rw [le_div_iff₀ (Real.sqrt_pos.2 hv), ← Real.sqrt_mul (by positivity)]
          exact Real.sqrt_le_one.2 h
        rw [min_eq_left h2, e]
        rw [min_eq_left (hmono.trans h2)] at ih
        have hp : 0 < sqrt ((n + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 (by positivity)
        have s1 := Real.sq_sqrt (show (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) by positivity)
        have s2 := Real.sq_sqrt (show (0 : ℝ) ≤ (n : ℝ) by positivity)
        have hn := Real.sqrt_nonneg (n : ℝ)
        have : 1 / sqrt ((n + 1 : ℕ) : ℝ) ≤ 2 * sqrt ((n + 1 : ℕ) : ℝ) - 2 * sqrt n := by
          rw [div_le_iff₀ hp]
          push_cast at s1 ⊢
          nlinarith [sq_nonneg (sqrt ((n : ℝ) + 1) - sqrt n)]
        linarith
      · have e : headT v (n + 1) = 0 := if_neg fun h' => h h'.2
        rw [e, add_zero]
        refine ih.trans ?_
        gcongr
  have hp : 0 < sqrt v := Real.sqrt_pos.2 hv
  rcases n with _ | n
  · simp only [Finset.range_zero, Finset.sum_empty]; positivity
  · refine (key n).trans ?_
    calc _ ≤ 2 * (1 / sqrt v) := by gcongr; exact min_le_right _ _
      _ = _ := by ring

lemma tailT_sum {v : ℝ} (hv : 0 < v) (n : ℕ) :
    ∑ j ∈ Finset.range n, tailT v j ≤ 4 * sqrt v := by
  have hp : 0 < sqrt v := Real.sqrt_pos.2 hv
  have key : ∀ n : ℕ, ∑ j ∈ Finset.range (n + 1), tailT v j ≤
      4 * max 0 (sqrt v - 1 / sqrt ((n + 1 : ℕ) : ℝ)) := by
    intro n
    induction n with
    | zero => simp [tailT]
    | succ m ih =>
      rw [Finset.sum_range_succ]
      generalize hN : m + 1 = N at ih ⊢
      have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
      have hn : (0 : ℝ) < N := by linarith
      have hr : 0 < sqrt (N : ℝ) := Real.sqrt_pos.2 hn
      have hq : 0 < sqrt ((N + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 (by positivity)
      have hpq' : sqrt (N : ℝ) ≤ sqrt ((N + 1 : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by push_cast; linarith)
      by_cases h : 1 < (N : ℝ) * v
      · have h1 : 1 < sqrt N * sqrt v := by
          rw [← Real.sqrt_mul hn.le]; exact Real.lt_sqrt_of_sq_lt (by simpa using h)
        have h2 : 0 ≤ sqrt v - 1 / sqrt N := by
          rw [sub_nonneg, div_le_iff₀ hr]; linarith
        rw [max_eq_right h2] at ih
        have e : tailT v N = 1 / (N * sqrt N) := if_pos h
        have s1 := Real.sq_sqrt (show (0 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) by positivity)
        have s2 := Real.sq_sqrt hn.le
        have hpq : sqrt ((N + 1 : ℕ) : ℝ) ≤ 3 / 2 * sqrt (N : ℝ) := by
          refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
          rw [mul_pow, s2]; push_cast; linarith
        set p := sqrt (N : ℝ)
        set q := sqrt ((N + 1 : ℕ) : ℝ)
        push_cast at s1
        have hd : (q - p) * (q + p) = 1 := by nlinarith
        have step : 1 / (N * p) ≤ 4 * (1 / p - 1 / q) := by
          have e2 : 1 / p - 1 / q = 1 / (p * q * (p + q)) := by
            rw [div_sub_div _ _ hr.ne' hq.ne', div_eq_div_iff (by positivity) (by positivity)]
            linear_combination (p * q) * hd
          rw [e2, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), ← s2]
          have h3 : q * (p + q) ≤ 3 / 2 * p * (p + 3 / 2 * p) := by gcongr
          have h4 : p * (q * (p + q)) ≤ p * (3 / 2 * p * (p + 3 / 2 * p)) := by gcongr
          have h5 : 0 < p ^ 3 := by positivity
          nlinarith
        rw [e]
        have := le_max_right 0 (sqrt v - 1 / q)
        linarith
      · have e : tailT v N = 0 := if_neg h
        rw [e, add_zero]
        exact ih.trans (by gcongr)
  rcases n with _ | n
  · simp
  · refine (key n).trans ?_
    gcongr
    exact max_le hp.le (sub_le_self _ (by positivity))

/-! ### The three estimates -/

/-- The term with the logarithm of `j v`. -/
lemma log_term {v : ℝ} (hv : 0 < v) (j : ℕ) :
    ‖log (j * v) * ((1 - cos (j * v)) / (j : ℝ) ^ 2)‖ ≤
      v * sqrt v * headT v j + 4 * sqrt v * tailT v j := by
  have hs : 0 < sqrt v := Real.sqrt_pos.2 hv
  have s2 := Real.sq_sqrt hv.le
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp only [Nat.cast_zero, zero_mul, Real.log_zero, norm_zero]
    have := headT_nonneg v 0; have := tailT_nonneg v 0; positivity
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have hr : 0 < sqrt (j : ℝ) := Real.sqrt_pos.2 hj'
  have r2 := Real.sq_sqrt hj'.le
  have hx : 0 < (j : ℝ) * v := by positivity
  have hc := Real.cos_le_one (j * v)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (div_nonneg (by linarith) (by positivity))]
  by_cases h : (j : ℝ) * v ≤ 1
  · have e1 : headT v j = 1 / sqrt j := if_pos ⟨hj, h⟩
    have e2 : tailT v j = 0 := if_neg (not_lt.2 h)
    have h1 := abs_log_le hx h
    have h2 : 1 - cos (j * v) ≤ (j * v) ^ 2 / 2 := by
      have := Real.one_sub_sq_div_two_le_cos (x := j * v); linarith
    rw [e1, e2, mul_zero, add_zero]
    calc _ ≤ 2 / sqrt (j * v) * ((j * v) ^ 2 / 2 / (j : ℝ) ^ 2) := by gcongr
      _ = v ^ 2 / (sqrt j * sqrt v) := by rw [Real.sqrt_mul hj'.le]; field_simp
      _ = _ := by rw [div_eq_iff (by positivity)]; nth_rewrite 1 [← s2]; field_simp; rw [s2]
  · have h' := not_le.1 h
    have e1 : headT v j = 0 := if_neg fun h3 => h h3.2
    have e2 : tailT v j = 1 / (j * sqrt j) := if_pos h'
    have h1 := abs_log_ge h'.le
    have h2 : 1 - cos (j * v) ≤ 2 := by have := Real.neg_one_le_cos (j * v); linarith
    rw [e1, e2, mul_zero, zero_add]
    calc _ ≤ 2 * sqrt (j * v) * (2 / (j : ℝ) ^ 2) := by gcongr
      _ = _ := by
        rw [Real.sqrt_mul hj'.le]
        have : (j : ℝ) ^ 2 = j * sqrt j * sqrt j := by nlinarith
        rw [this]; field_simp; ring

/-- `∑ w_j (1 - cos (j v)) = (π/2) v log (1/v)` up to `O(v)` and `O(v² log (1/v))`. -/
theorem cos_weight {v : ℝ} (hv : 0 < v) (hv1 : v ≤ 1) :
    Summable (fun j : ℕ => lw j * (1 - cos (j * v))) ∧
      |∑' j : ℕ, lw j * (1 - cos (j * v)) - -log v * (Real.pi * v / 2 - v ^ 2 / 4)| ≤ 18 * v := by
  have hs : 0 < sqrt v := Real.sqrt_pos.2 hv
  have h1 := cos_sum hv.le (by have := Real.pi_gt_three; linarith)
  let B : ℕ → ℝ := fun j => v * sqrt v * headT v j + 4 * sqrt v * tailT v j
  have hB0 (j : ℕ) : 0 ≤ B j := by
    have := headT_nonneg v j; have := tailT_nonneg v j; simp only [B]; positivity
  have hBs (n : ℕ) : ∑ j ∈ Finset.range n, B j ≤ 18 * v := by
    simp only [B, Finset.sum_add_distrib, ← Finset.mul_sum]
    calc _ ≤ v * sqrt v * (2 / sqrt v) + 4 * sqrt v * (4 * sqrt v) := by
          gcongr
          · exact headT_sum hv n
          · exact tailT_sum hv n
      _ = _ := by
          have s2 := Real.mul_self_sqrt hv.le
          have : v * sqrt v * (2 / sqrt v) = 2 * v := by field_simp
          rw [this]; linear_combination 16 * s2
  have hBS := summable_of_sum_range_le hB0 hBs
  have h2 : Summable fun j : ℕ => log (j * v) * ((1 - cos (j * v)) / (j : ℝ) ^ 2) :=
    Summable.of_norm_bounded hBS fun j => log_term hv j
  have h3 : |∑' j : ℕ, log (j * v) * ((1 - cos (j * v)) / (j : ℝ) ^ 2)| ≤ 18 * v :=
    (tsum_of_norm_bounded hBS.hasSum fun j => log_term hv j).trans
      (Real.tsum_le_of_sum_range_le hB0 hBs)
  have h4 := (h1.mul_left (-log v)).add h2.hasSum
  have h5 : (fun j : ℕ => -log v * ((1 - cos (j * v)) / (j : ℝ) ^ 2) +
      log (j * v) * ((1 - cos (j * v)) / (j : ℝ) ^ 2)) = fun j : ℕ => lw j * (1 - cos (j * v)) := by
    funext j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [lw]
    · rw [Real.log_mul (by exact_mod_cast hj.ne') hv.ne', lw]; ring
  rw [h5] at h4
  refine ⟨h4.summable, ?_⟩
  rw [h4.tsum_eq, add_sub_cancel_left]
  exact h3

/-- `∑_{j v > 1} w_j ≤ 12 v log (1/v)`. -/
theorem tail_weight {v : ℝ} (hv : 0 < v) (hv1 : 1 ≤ -log v) :
    Summable (fun j : ℕ => lw j * (if 1 < j * v then 1 else 0)) ∧
      ∑' j : ℕ, lw j * (if 1 < j * v then 1 else 0) ≤ 12 * lV v := by
  have hs : 0 < sqrt v := Real.sqrt_pos.2 hv
  have hb (j : ℕ) : lw j * (if 1 < j * v then 1 else 0) ≤ 3 * -log v * sqrt v * tailT v j := by
    by_cases h : 1 < (j : ℝ) * v
    · have hj' : (0 : ℝ) < j := by
        by_contra h'; have : (j : ℝ) * v ≤ 0 := by nlinarith
        linarith
      have hr : 0 < sqrt (j : ℝ) := Real.sqrt_pos.2 hj'
      have r2 := Real.sq_sqrt hj'.le
      have e2 : tailT v j = 1 / (j * sqrt j) := if_pos h
      have h1 : 1 ≤ sqrt j * sqrt v := by
        rw [← Real.sqrt_mul hj'.le]; exact Real.one_le_sqrt.2 h.le
      have h2 := (le_abs_self _).trans (abs_log_ge h.le)
      rw [Real.log_mul hj'.ne' hv.ne', Real.sqrt_mul hj'.le] at h2
      have h3 : log j ≤ 3 * -log v * (sqrt j * sqrt v) := by nlinarith
      rw [if_pos h, mul_one, e2, lw, div_le_iff₀ (by positivity)]
      refine h3.trans (le_of_eq ?_)
      have : (j : ℝ) ^ 2 = j * sqrt j * sqrt j := by nlinarith
      rw [this]; field_simp
    · rw [if_neg h, mul_zero]
      have := tailT_nonneg v j; positivity
  have h0 (j : ℕ) : 0 ≤ lw j * (if 1 < j * v then 1 else 0) :=
    mul_nonneg (lw_nonneg j) (by split_ifs <;> norm_num)
  have hsum (n : ℕ) : ∑ j ∈ Finset.range n, lw j * (if 1 < j * v then 1 else 0) ≤ 12 * lV v := by
    refine (Finset.sum_le_sum fun j _ => hb j).trans ?_
    rw [← Finset.mul_sum]
    calc _ ≤ 3 * -log v * sqrt v * (4 * sqrt v) := by gcongr; exact tailT_sum hv n
      _ = _ := by
        have s2 := Real.mul_self_sqrt hv.le
        rw [lV]; linear_combination 12 * -log v * s2
  exact ⟨summable_of_sum_range_le h0 hsum, Real.tsum_le_of_sum_range_le h0 hsum⟩

end CriticalFK.P34
