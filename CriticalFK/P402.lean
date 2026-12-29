import CriticalFK.P402Factorial
import CriticalFK.P402Rows
import CriticalFK.P402Levels

/-! P402: the exponential erasure moment (p.200), without hypotheses. -/
noncomputable section
open scoped BigOperators ENNReal Topology Classical
namespace CriticalFK.P402
open CriticalFK.S21

/-- One-step weights: a point mass at a forced coordinate, the raw law elsewhere. -/
def mixWeight {n : ℕ} (I : Finset (Fin n)) (z : Fin n → Fin 2 × ℤ) (k : ℕ) (a : Fin 2 × ℤ) :
    ℝ≥0∞ :=
  if h : k < n then (if ⟨k, h⟩ ∈ I then (if a = z ⟨k, h⟩ then 1 else 0) else sideWeight a) else 0

theorem mix_sum_le {n : ℕ} (I : Finset (Fin n)) (z : Fin n → Fin 2 × ℤ) (k : ℕ)
    (f : Fin 2 × ℤ → ℝ≥0∞) {B : ℝ≥0∞}
    (h1 : ∀ h : k < n, (⟨k, h⟩ : Fin n) ∈ I → f (z ⟨k, h⟩) ≤ B)
    (h2 : ∀ h : k < n, (⟨k, h⟩ : Fin n) ∉ I → ∑' a, sideWeight a * f a ≤ B) :
    ∑' a, mixWeight I z k a * f a ≤ B := by
  unfold mixWeight
  by_cases h : k < n
  · by_cases hi : (⟨k, h⟩ : Fin n) ∈ I
    · simp only [h, hi, dite_true, ite_true, ite_mul, one_mul, zero_mul, tsum_ite_eq]
      exact h1 h hi
    · simpa only [h, hi, dite_true, ite_false] using h2 h hi
  · simp [h]

theorem mix_integral {n : ℕ} (I : Finset (Fin n)) (z : Fin n → Fin 2 × ℤ)
    (F : (Fin n → Fin 2 × ℤ) → ℝ≥0∞) :
    forcedIntegral I z F =
      ∑' w : Fin n → Fin 2 × ℤ, (∏ i : Fin n, mixWeight I z i (w i)) * F w := by
  rw [forcedIntegral_eq]
  refine tsum_congr fun w => ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [mixWeight, i.2, dite_true, Fin.eta, sideWeight]

theorem prod_moment {n : ℕ} (q f : ℕ → Fin 2 × ℤ → ℝ≥0∞) (κ : ℕ → ℝ)
    (h : ∀ k < n, ∑' a, q k a * f k a ≤ ENNReal.ofReal (Real.exp (κ k))) :
    ∑' w : Fin n → Fin 2 × ℤ, (∏ i : Fin n, q i (w i)) * ∏ i : Fin n, f i (w i) ≤
      ENNReal.ofReal (Real.exp (∑ k ∈ Finset.range n, κ k)) := by
  simp_rw [← Finset.prod_mul_distrib]
  rw [F10.tsum_prod_fin n (fun _ => Fin 2 × ℤ) (fun i a => q i a * f i a),
    ← Fin.sum_univ_eq_sum_range, Real.exp_sum,
    ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le]
  exact Finset.prod_le_prod fun i _ => h i i.2

theorem exp_mean_le (x₁ x₂ x₃ x₄ x₅ : ℝ) :
    Real.exp ((x₁ + x₂ + x₃ + x₄ + x₅) / 5) ≤
      Real.exp x₁ + Real.exp x₂ + Real.exp x₃ + Real.exp x₄ + Real.exp x₅ := by
  have h₁ := Real.exp_pos x₁
  have h₂ := Real.exp_pos x₂
  have h₃ := Real.exp_pos x₃
  have h₄ := Real.exp_pos x₄
  have h₅ := Real.exp_pos x₅
  by_contra h
  rw [not_le] at h
  have k₁ := Real.exp_lt_exp.1 (show Real.exp x₁ < Real.exp ((x₁ + x₂ + x₃ + x₄ + x₅) / 5) by linarith)
  have k₂ := Real.exp_lt_exp.1 (show Real.exp x₂ < Real.exp ((x₁ + x₂ + x₃ + x₄ + x₅) / 5) by linarith)
  have k₃ := Real.exp_lt_exp.1 (show Real.exp x₃ < Real.exp ((x₁ + x₂ + x₃ + x₄ + x₅) / 5) by linarith)
  have k₄ := Real.exp_lt_exp.1 (show Real.exp x₄ < Real.exp ((x₁ + x₂ + x₃ + x₄ + x₅) / 5) by linarith)
  have k₅ := Real.exp_lt_exp.1 (show Real.exp x₅ < Real.exp ((x₁ + x₂ + x₃ + x₄ + x₅) / 5) by linarith)
  linarith

theorem ErasureMoment_of : ErasureMoment := by
  intro D R M hD hR _
  obtain ⟨C, hC, hstep⟩ := step_moments
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  refine ⟨1 / (20 * D), C + 6, Real.exp 8, by positivity, by positivity,
    Real.one_lt_exp_iff.2 (by norm_num), ?_⟩
  intro m n s U E I z hsR hr _ hE hDe hI
  have hR2 : 2 ≤ s.R := hsR ▸ hR
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h := prod_moment (n := n) (mixWeight I z) (fun _ _ => 1) (fun _ => 0) fun k _ => by
      refine mix_sum_le I z k _ (fun _ _ => by simp) fun _ _ => ?_
      simpa using sideWeight_sum
    rw [mix_integral]
    simpa using h
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set a : Fin m → ℕ := fun e => (E.first e).toNat with ha
  set b : Fin m → ℕ := fun e => (E.last e).toNat with hb
  have hae : ∀ e, ((a e : ℕ) : ℤ) = E.first e := fun e => Int.toNat_of_nonneg (hE e).2.1
  have hbe : ∀ e, ((b e : ℕ) : ℤ) = E.last e := fun e =>
    Int.toNat_of_nonneg ((hE e).2.1.trans (hE e).2.2.1)
  have hab : ∀ e, a e ≤ b e := fun e => by have := (hE e).2.2.1; have := hae e; have := hbe e; omega
  have hbn : ∀ e, b e ≤ n := fun e => by have := (hE e).2.2.2.1; have := hbe e; omega
  set cov : ℕ → Prop := fun k => ∃ e, k ∈ Finset.Ico (a e) (b e) with hcov
  set Q : ℕ → Prop := fun k => ∃ e, k = a e ∨ k = b e with hQ
  set j : ℕ → ℕ := fun k =>
    (Finset.univ.filter fun e => k ∈ Finset.Ico (a e) (b e)).sup E.depth with hj
  set p : ℕ → ℝ := fun k => s.P (j k) with hpdef
  have hjJ : ∀ k, j k ≤ s.J + 1 := fun k =>
    Finset.sup_le fun e _ => (hE e).1.trans (Nat.le_succ _)
  have hrj : ∀ i ≤ s.J + 1, Real.exp 8 ≤ s.r i := fun i hi => r_lower s hR2 (Real.exp_pos 8) hr hi
  have hP1 : ∀ i ≤ s.J + 1, 1 ≤ s.P i := fun i hi => (cut_bounds (hrj i hi)).1
  have hp : ∀ k, 0 < p k := fun k => by linarith [hP1 _ (hjJ k)]
  have hc : ∀ k, ¬ Q (k + 1) → p (k + 1) = p k := by
    intro k hk
    simp only [hpdef, hj]
    congr 2
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
    have h1 : k + 1 ≠ a e := fun h => hk ⟨e, Or.inl h⟩
    have h2 : k + 1 ≠ b e := fun h => hk ⟨e, Or.inr h⟩
    omega
  have hple : ∀ e, ∀ k ∈ Finset.Ico (a e) (b e), p k ≤ s.P (E.depth e) := fun e k hk =>
    P_antitone s hR2 hr (Finset.le_sup (f := E.depth) (by simpa using hk)) (hjJ k)
  -- the deterministic bound
  have hdet : ∀ w : Fin n → Fin 2 × ℤ, 1 / (20 * D) *
      ∑ e, erasureSize (wordPath w) (E.first e) (E.last e) (s.P (E.depth e)) ≤
      (tot Q (ext (stepFn cov p 0 1) w) n / 2 + tot Q (ext (stepFn cov p 0 (-1)) w) n / 2 +
        tot Q (ext (stepFn cov p 1 1) w) n / 2 + tot Q (ext (stepFn cov p 1 (-1)) w) n / 2 +
        ∑ i : Fin n, bigFn cov p i (w i)) / 5 := by
    intro w
    have h := rows_le (Q := Q) (cov := cov) hp hc a b (fun e => s.P (E.depth e)) (fun e => ⟨e, Or.inl rfl⟩) hbn
      (fun e k hk => ⟨e, hk⟩) hple
      (fun e => by linarith [hP1 (E.depth e) ((hE e).1.trans (Nat.le_succ _))])
      (fun v hv => row_sum s hR2 hr hv E.depth (fun e => (hE e).1) hDe) w
    simp only [hae, hbe, Fin.sum_univ_two] at h
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans (le_of_eq ?_)
    field_simp
    ring
  -- the cost of each step
  set κ : ℕ → ℝ := fun k => (if ∃ h : k < n, (⟨k, h⟩ : Fin n) ∈ I then 1 else 0) +
    ∑ e, if k ∈ Finset.Ico (a e) (b e) then C / s.r (E.depth e) else 0 with hκdef
  have hre : ∀ e, 0 < s.r (E.depth e) := fun e =>
    (Real.exp_pos 8).trans_le (hrj _ ((hE e).1.trans (Nat.le_succ _)))
  have hterm : ∀ k e, 0 ≤ if k ∈ Finset.Ico (a e) (b e) then C / s.r (E.depth e) else 0 := by
    intro k e
    have := hre e
    split_ifs <;> positivity
  have hsum0 : ∀ k, 0 ≤ ∑ e, if k ∈ Finset.Ico (a e) (b e) then C / s.r (E.depth e) else 0 :=
    fun k => Finset.sum_nonneg fun e _ => hterm k e
  have hκ0 : ∀ k, 0 ≤ κ k := fun k => by
    have := hsum0 k
    simp only [hκdef]
    split_ifs <;> linarith
  have hκforced : ∀ k (h : k < n), (⟨k, h⟩ : Fin n) ∈ I → 1 ≤ κ k := fun k h hi => by
    have h1 := hsum0 k
    have h2 : ∃ h : k < n, (⟨k, h⟩ : Fin n) ∈ I := ⟨h, hi⟩
    simp only [hκdef, h2, ite_true]
    linarith
  have hκcov : ∀ k, cov k → C / s.r (j k) ≤ κ k := fun k hk => by
    obtain ⟨e₀, he₀⟩ := hk
    obtain ⟨e, he, hje⟩ := Finset.exists_mem_eq_sup
      (Finset.univ.filter fun e => k ∈ Finset.Ico (a e) (b e)) ⟨e₀, by simpa using he₀⟩ E.depth
    have hke := (Finset.mem_filter.1 he).2
    have h1 := Finset.single_le_sum (fun e _ => hterm k e) (Finset.mem_univ e)
    simp only [hke, ite_true] at h1
    have h2 : j k = E.depth e := hje
    rw [h2]
    refine h1.trans ?_
    simp only [hκdef]
    split_ifs <;> linarith
  have hκsum : ∑ k ∈ Finset.range n, κ k ≤ (1 + C) * m := by
    simp only [hκdef]
    rw [Finset.sum_add_distrib, Finset.sum_comm]
    have h1 : ∑ k ∈ Finset.range n, (if ∃ h : k < n, (⟨k, h⟩ : Fin n) ∈ I then (1 : ℝ) else 0) ≤ m := by
      rw [← Fin.sum_univ_eq_sum_range
        (fun k => if ∃ h : k < n, (⟨k, h⟩ : Fin n) ∈ I then (1 : ℝ) else 0)]
      have h2 : ∀ i : Fin n, (∃ h : (i : ℕ) < n, (⟨i, h⟩ : Fin n) ∈ I) ↔ i ∈ I :=
        fun i => ⟨fun ⟨_, h⟩ => h, fun h => ⟨i.2, h⟩⟩
      simp only [h2, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast hI
    have h3 : ∀ e, ∑ k ∈ Finset.range n,
        (if k ∈ Finset.Ico (a e) (b e) then C / s.r (E.depth e) else 0) ≤ C := by
      intro e
      rw [← Finset.sum_filter]
      have hs : (Finset.range n).filter (fun k => k ∈ Finset.Ico (a e) (b e)) =
          Finset.Ico (a e) (b e) := by
        ext k
        have := hbn e
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
        omega
      rw [hs, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub (hab e)]
      have hl := box_length hE e
      rw [← hae, ← hbe, Int.cast_natCast, Int.cast_natCast] at hl
      rw [← mul_div_assoc, div_le_iff₀ (hre e), mul_comm]
      gcongr
    calc _ ≤ (m : ℝ) + ∑ _e : Fin m, C := add_le_add h1 (Finset.sum_le_sum fun e _ => h3 e)
      _ = _ := by simp; ring
  -- one-step moments
  have hq : ∀ k < n, ∑' x, mixWeight I z k x ≤ 1 := fun k _ => by
    simpa using mix_sum_le I z k (fun _ => 1) (B := 1) (fun _ _ => le_rfl)
      fun _ _ => by simpa using sideWeight_sum
  have hmom : ∀ (c : Fin 2) (σ : ℝ), |σ| = 1 → ∀ k < n, ∑' x, mixWeight I z k x *
      ENNReal.ofReal (Real.exp (stepFn cov p c σ k x)) ≤ ENNReal.ofReal (Real.exp (κ k)) := by
    intro c σ hσ k _
    refine mix_sum_le I z k _ (fun h hi => ?_) fun h hi => ?_
    · refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (le_trans ?_ (hκforced k h hi)))
      unfold stepFn
      split_ifs with h1 h2
      · refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_div, hσ, abs_of_pos (hp k), one_div, ← div_eq_inv_mul,
          div_le_one (hp k)]
        exact h2.2
      · exact zero_le_one
      · exact zero_le_one
    · by_cases h1 : cov k
      · simp only [stepFn, h1, ite_true]
        refine ((hstep _ (hrj _ (hjJ k))).1 c (σ / p k) ?_).trans
          (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (hκcov k h1)))
        rw [abs_div, hσ, abs_of_pos (hp k)]
        exact le_rfl
      · simp only [stepFn, h1, ite_false, Real.exp_zero, ENNReal.ofReal_one, mul_one]
        refine sideWeight_sum.trans ?_
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (hκ0 k))
  have hbig : ∀ k < n, ∑' x, mixWeight I z k x *
      ENNReal.ofReal (Real.exp (bigFn cov p k x)) ≤ ENNReal.ofReal (Real.exp (κ k)) := by
    intro k _
    refine mix_sum_le I z k _ (fun h hi => ?_) fun h hi => ?_
    · refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (le_trans ?_ (hκforced k h hi)))
      unfold bigFn
      split_ifs <;> norm_num
    · by_cases h1 : cov k
      · simp only [bigFn, h1, ite_true]
        exact ((hstep _ (hrj _ (hjJ k))).2).trans
          (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (hκcov k h1)))
      · simp only [bigFn, h1, ite_false, Real.exp_zero, ENNReal.ofReal_one, mul_one]
        refine sideWeight_sum.trans ?_
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (hκ0 k))
  -- the restarts
  have hrestart : ∏ k ∈ Finset.range n, (if Q k then (2 : ℝ) else 1) ≤ Real.exp (2 * m) := by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    have hsub : (Finset.range n).filter Q ⊆ Finset.univ.image a ∪ Finset.univ.image b := by
      intro k hk
      obtain ⟨e, h | h⟩ := (Finset.mem_filter.1 hk).2
      · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨e, Finset.mem_univ _, h.symm⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨e, Finset.mem_univ _, h.symm⟩)
    have hcard : ((Finset.range n).filter Q).card ≤ 2 * m := by
      refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
      have h1 : (Finset.univ.image a).card ≤ m := Finset.card_image_le.trans (by simp)
      have h2 : (Finset.univ.image b).card ≤ m := Finset.card_image_le.trans (by simp)
      omega
    calc (2 : ℝ) ^ ((Finset.range n).filter Q).card ≤ 2 ^ (2 * m) :=
          pow_le_pow_right₀ (by norm_num) hcard
      _ ≤ Real.exp 1 ^ (2 * m) := by
          gcongr; linarith [Real.add_one_le_exp (1 : ℝ)]
      _ = _ := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
  set B : ℝ := 2 * Real.exp ((3 + C) * m) with hBdef
  have hB0 : 0 ≤ B := by positivity
  have htot : ∀ (c : Fin 2) (σ : ℝ), |σ| = 1 →
      ∑' w : Fin n → Fin 2 × ℤ, (∏ i : Fin n, mixWeight I z i (w i)) *
        ENNReal.ofReal (Real.exp (tot Q (ext (stepFn cov p c σ) w) n / 2)) ≤ ENNReal.ofReal B := by
    intro c σ hσ
    refine (tot_moment _ _ κ n hq (fun k _ => hκ0 k) (hmom c σ hσ)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [Finset.prod_mul_distrib, ← Real.exp_sum, hBdef]
    have : Real.exp ((3 + C) * m) = Real.exp (2 * m) * Real.exp ((1 + C) * m) := by
      rw [← Real.exp_add]; ring_nf
    rw [this]
    refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ (Real.exp_le_exp.2 hκsum)
      (Real.exp_pos _).le (Real.exp_pos _).le) (by norm_num)
    refine le_trans (le_of_eq (Finset.prod_congr rfl fun k _ => ?_)) hrestart
    by_cases hQk : Q k
    · rw [ite_eq_left hQk, ite_eq_left hQk]
    · rw [ite_eq_right hQk, ite_eq_right hQk]
  have hbigtot : ∑' w : Fin n → Fin 2 × ℤ, (∏ i : Fin n, mixWeight I z i (w i)) *
      ENNReal.ofReal (Real.exp (∑ i : Fin n, bigFn cov p i (w i))) ≤ ENNReal.ofReal B := by
    have h := prod_moment (n := n) (mixWeight I z)
      (fun k x => ENNReal.ofReal (Real.exp (bigFn cov p k x))) κ hbig
    simp_rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le, ← Real.exp_sum] at h
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : Real.exp (∑ k ∈ Finset.range n, κ k) ≤ Real.exp ((3 + C) * m) :=
      Real.exp_le_exp.2 (by linarith)
    linarith [Real.exp_pos ((3 + C) * m)]
  rw [mix_integral]
  calc _ ≤ ∑' w : Fin n → Fin 2 × ℤ, (∏ i : Fin n, mixWeight I z i (w i)) *
        (ENNReal.ofReal (Real.exp (tot Q (ext (stepFn cov p 0 1) w) n / 2)) +
          ENNReal.ofReal (Real.exp (tot Q (ext (stepFn cov p 0 (-1)) w) n / 2)) +
          ENNReal.ofReal (Real.exp (tot Q (ext (stepFn cov p 1 1) w) n / 2)) +
          ENNReal.ofReal (Real.exp (tot Q (ext (stepFn cov p 1 (-1)) w) n / 2)) +
          ENNReal.ofReal (Real.exp (∑ i : Fin n, bigFn cov p i (w i)))) := by
        refine ENNReal.tsum_le_tsum fun w => mul_le_mul_right ?_ _
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal
          ((Real.exp_le_exp.2 (hdet w)).trans (exp_mean_le _ _ _ _ _))
    _ ≤ ENNReal.ofReal B + ENNReal.ofReal B + ENNReal.ofReal B + ENNReal.ofReal B +
          ENNReal.ofReal B := by
        simp only [mul_add, ENNReal.tsum_add]
        have h1 : |(1 : ℝ)| = 1 := by norm_num
        have h2 : |(-1 : ℝ)| = 1 := by norm_num
        exact add_le_add (add_le_add (add_le_add (add_le_add (htot 0 1 h1) (htot 0 (-1) h2))
          (htot 1 1 h1)) (htot 1 (-1) h2)) hbigtot
    _ = ENNReal.ofReal (5 * B) := by
        rw [← ENNReal.ofReal_add hB0 hB0, ← ENNReal.ofReal_add (by positivity) hB0,
          ← ENNReal.ofReal_add (by positivity) hB0, ← ENNReal.ofReal_add (by positivity) hB0]
        congr 1; ring
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have h1 : (10 : ℝ) ≤ Real.exp (3 * m) := by
          have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          calc (10 : ℝ) ≤ 2.7 ^ 3 := by norm_num
            _ ≤ Real.exp 1 ^ 3 := by gcongr
            _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
            _ ≤ _ := Real.exp_le_exp.2 (by linarith)
        calc 5 * B = 10 * Real.exp ((3 + C) * m) := by rw [hBdef]; ring
          _ ≤ Real.exp (3 * m) * Real.exp ((3 + C) * m) := by gcongr
          _ = _ := by rw [← Real.exp_add]; ring_nf

end CriticalFK.P402

example : CriticalFK.S21.ForcedFactorization := CriticalFK.P402.ForcedFactorization_of
example : CriticalFK.S21.FactorialUnionBound := CriticalFK.P402.FactorialUnionBound_of
example : CriticalFK.S21.U11_2_Factorial := CriticalFK.P402.U11_2_Factorial_of
example : CriticalFK.S21.ErasureMoment := CriticalFK.P402.ErasureMoment_of
#print axioms CriticalFK.P402.ForcedFactorization_of
#print axioms CriticalFK.P402.FactorialUnionBound_of
#print axioms CriticalFK.P402.U11_2_Factorial_of
#print axioms CriticalFK.P402.ErasureMoment_of
