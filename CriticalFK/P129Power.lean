import CriticalFK.P129Expand

/-! P129. The real part of a power series in `φ z + ψ w` is a kernel with a signed expansion. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal
namespace CriticalFK.P129
variable {V : Window}

/-- The phase of a complex number. -/
def ph (c : ℂ) : ℂ := if c = 0 then 1 else c / ‖c‖
theorem norm_ph (c : ℂ) : ‖ph c‖ = 1 := by
  unfold ph
  split_ifs with h
  · simp
  · rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h)]
theorem ph_mul (c : ℂ) : (‖c‖ : ℂ) * ph c = c := by
  unfold ph
  split_ifs with h
  · simp [h]
  · exact mul_div_cancel₀ _ (by exact_mod_cast norm_ne_zero_iff.2 h)

/-- **The real part of a power series in `φ z + ψ w`** is a kernel with an expansion. -/
theorem hasExpn_series {c : ℕ → ℂ} {F : ℂ → ℂ} {φ ψ : ℂ → ℂ} {M r ρ : ℝ} (hρ : 0 < ρ) (hr : 2 * ρ < r)
    (hc : ∀ n, ‖c n‖ ≤ M / r ^ n) (hF : ∀ u : ℂ, ‖u‖ ≤ 2 * ρ → HasSum (fun n => c n * u ^ n) (F u))
    (hφ : ContinuousOn φ (points V)) (hψ : ContinuousOn ψ (points V))
    (hφ1 : ∀ z ∈ points V, ‖φ z‖ ≤ ρ) (hψ1 : ∀ z ∈ points V, ‖ψ z‖ ≤ ρ)
    (hs : ∀ z ∈ points V, ∀ w ∈ points V, (F (φ z + ψ w)).re = (F (φ w + ψ z)).re) :
    HasExpn V fun z w => (F (φ z + ψ w)).re := by
  have hr0 : 0 < r := by linarith
  have hM : 0 ≤ M := by have := (norm_nonneg _).trans (hc 0); simpa using this
  set x := 2 * ρ / r with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x < 1 := (div_lt_one hr0).2 hr
  -- the absolute coefficients
  let C : ℕ × ℕ → ℝ := fun p => ‖c (p.1 + p.2)‖ * ((p.1 + p.2).choose p.1 : ℝ) * ρ ^ (p.1 + p.2)
  have hC0 : ∀ p, 0 ≤ C p := fun p => by positivity
  have hC : ∀ p, C p ≤ M * (x ^ p.1 * x ^ p.2) := fun p => by
    have h1 : ((p.1 + p.2).choose p.1 : ℝ) ≤ 2 ^ (p.1 + p.2) := by exact_mod_cast Nat.choose_le_two_pow _ _
    calc C p ≤ M / r ^ (p.1 + p.2) * 2 ^ (p.1 + p.2) * ρ ^ (p.1 + p.2) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul (hc _) h1 (by positivity) (by positivity)) (by positivity)
      _ = _ := by rw [← pow_add, hx, div_pow, mul_pow]; ring
  have hsq : Summable fun p : ℕ × ℕ => √(C p) := by
    have h1 : √x < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using hx1
    have h2 := summable_geometric_of_lt_one (Real.sqrt_nonneg x) h1
    refine Summable.of_nonneg_of_le (fun p => Real.sqrt_nonneg _) (fun p => ?_)
      ((h2.mul_of_nonneg h2 (fun _ => by positivity) fun _ => by positivity).mul_left √M)
    refine (Real.sqrt_le_sqrt (hC p)).trans (le_of_eq ?_)
    rw [Real.sqrt_mul hM, Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (x ^ p.1), Real.sqrt_eq_rpow (x ^ p.2),
      ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hx0, ← Real.rpow_mul hx0, mul_comm _ (1 / 2 : ℝ),
      mul_comm (p.2 : ℝ) (1 / 2 : ℝ), Real.rpow_mul hx0, Real.rpow_mul hx0, Real.rpow_natCast, Real.rpow_natCast,
      ← Real.sqrt_eq_rpow]
  have hCs : Summable C :=
    Summable.of_nonneg_of_le hC0 hC (((summable_geometric_of_lt_one hx0 hx1).mul_of_nonneg
      (summable_geometric_of_lt_one hx0 hx1) (fun _ => by positivity) fun _ => by positivity).mul_left M)
  -- the double series
  have hdbl : ∀ z ∈ points V, ∀ w ∈ points V, HasSum (fun p : ℕ × ℕ =>
      c (p.1 + p.2) * ((p.1 + p.2).choose p.1 : ℂ) * (φ z ^ p.1 * ψ w ^ p.2)) (F (φ z + ψ w)) := by
    intro z hz w hw
    have hS : Summable (fun p : ℕ × ℕ => c (p.1 + p.2) * ((p.1 + p.2).choose p.1 : ℂ) * (φ z ^ p.1 * ψ w ^ p.2)) := by
      refine Summable.of_norm_bounded hCs fun p => ?_
      simp only [C]
      rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast, pow_add]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hφ1 z hz) _)
        (pow_le_pow_left₀ (norm_nonneg _) (hψ1 w hw) _) (by positivity) (by positivity)) (by positivity)
    have h1 := (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.2 hS.hasSum
    have h2 := h1.sigma (g := fun n => c n * (φ z + ψ w) ^ n) fun n => by
      have h3 := hasSum_fintype fun q : Finset.HasAntidiagonal.antidiagonal n =>
        c (q.1.1 + q.1.2) * ((q.1.1 + q.1.2).choose q.1.1 : ℂ) * (φ z ^ q.1.1 * ψ w ^ q.1.2)
      have e : c n * (φ z + ψ w) ^ n = ∑ q : Finset.HasAntidiagonal.antidiagonal n,
          c (q.1.1 + q.1.2) * ((q.1.1 + q.1.2).choose q.1.1 : ℂ) * (φ z ^ q.1.1 * ψ w ^ q.1.2) := by
        rw [(Commute.all (φ z) (ψ w)).add_pow', Finset.mul_sum, ← Finset.sum_coe_sort]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal.1 q.2, nsmul_eq_mul]; ring
      rw [e]; exact h3
    have h4 := hF (φ z + ψ w) ((norm_add_le _ _).trans (by linarith [hφ1 z hz, hψ1 w hw]))
    rw [h4.unique h2]
    exact hS.hasSum
  have hρp : ∀ n : ℕ, (ρ ^ n : ℝ) ≠ 0 := fun n => (pow_pos hρ n).ne'
  have hn1 : ∀ z ∈ points V, ∀ n : ℕ, ∀ a : ℂ, ‖a‖ = 1 → ‖a * (φ z / ρ) ^ n‖ ≤ 1 := fun z hz n a ha => by
    rw [norm_mul, ha, one_mul, norm_pow, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
    exact pow_le_one₀ (by positivity) ((div_le_one hρ).2 (hφ1 z hz))
  have hn2 : ∀ z ∈ points V, ∀ n : ℕ, ‖(ψ z / ρ) ^ n‖ ≤ 1 := fun z hz n => by
    rw [norm_pow, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
    exact pow_le_one₀ (by positivity) ((div_le_one hρ).2 (hψ1 z hz))
  refine hasExpn_bilin (ι := (ℕ × ℕ) × Bool) (c := fun q => if q.2 then C q.1 else -C q.1)
    (f := fun q z => if q.2 then (ph (c (q.1.1 + q.1.2)) * (φ z / ρ) ^ q.1.1).re else
      (ph (c (q.1.1 + q.1.2)) * (φ z / ρ) ^ q.1.1).im)
    (g := fun q w => if q.2 then ((ψ w / ρ) ^ q.1.2).re else ((ψ w / ρ) ^ q.1.2).im) ?_ ?_ ?_ ?_ ?_ ?_ hs
  · refine (summable_prod_of_nonneg fun p => Real.sqrt_nonneg _).2 ⟨fun i => (hasSum_fintype _).summable, ?_⟩
    simp only [tsum_fintype, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, abs_neg, abs_of_nonneg (hC0 _)]
    exact hsq.add hsq
  · rintro ⟨q, b⟩
    have h : ContinuousOn (fun z => ph (c (q.1 + q.2)) * (φ z / ρ) ^ q.1) (points V) :=
      continuousOn_const.mul ((hφ.div_const _).pow _)
    cases b
    · exact Complex.continuous_im.comp_continuousOn h
    · exact Complex.continuous_re.comp_continuousOn h
  · rintro ⟨q, b⟩
    have h : ContinuousOn (fun z => (ψ z / ρ) ^ q.2) (points V) := (hψ.div_const _).pow _
    cases b
    · exact Complex.continuous_im.comp_continuousOn h
    · exact Complex.continuous_re.comp_continuousOn h
  · rintro ⟨q, b⟩ z hz
    have h := hn1 z hz q.1 _ (norm_ph (c (q.1 + q.2)))
    cases b
    · simpa using (Complex.abs_im_le_norm _).trans h
    · simpa using (Complex.abs_re_le_norm _).trans h
  · rintro ⟨q, b⟩ z hz
    have h := hn2 z hz q.2
    cases b
    · simpa only [Bool.false_eq_true, ite_false] using (Complex.abs_im_le_norm _).trans h
    · simpa only [ite_true] using (Complex.abs_re_le_norm _).trans h
  · intro z hz w hw
    have h1 := Complex.hasSum_re (hdbl z hz w hw)
    set G : (ℕ × ℕ) × Bool → ℝ := fun q => (if q.2 then C q.1 else -C q.1) *
      ((if q.2 then (ph (c (q.1.1 + q.1.2)) * (φ z / ρ) ^ q.1.1).re else
        (ph (c (q.1.1 + q.1.2)) * (φ z / ρ) ^ q.1.1).im) *
      if q.2 then ((ψ w / ρ) ^ q.1.2).re else ((ψ w / ρ) ^ q.1.2).im) with hG
    have hGs : Summable G := by
      refine Summable.of_norm_bounded (g := fun q => C q.1) ?_ ?_
      · refine (summable_prod_of_nonneg fun p => hC0 _).2 ⟨fun i => (hasSum_fintype _).summable, ?_⟩
        simp only [tsum_fintype, Fintype.sum_bool]
        exact hCs.add hCs
      · rintro ⟨q, b⟩
        have h := hn1 z hz q.1 _ (norm_ph (c (q.1 + q.2)))
        have h' := hn2 w hw q.2
        cases b
        · simp only [hG, Bool.false_eq_true, ite_false, norm_mul, norm_neg, Real.norm_eq_abs, abs_of_nonneg (hC0 _)]
          exact mul_le_of_le_one_right (hC0 _) (le_one_mul ((Complex.abs_im_le_norm _).trans h) (abs_nonneg _)
            ((Complex.abs_im_le_norm _).trans h'))
        · simp only [hG, ite_true, norm_mul, Real.norm_eq_abs, abs_of_nonneg (hC0 _)]
          exact mul_le_of_le_one_right (hC0 _) (le_one_mul ((Complex.abs_re_le_norm _).trans h) (abs_nonneg _)
            ((Complex.abs_re_le_norm _).trans h'))
    have h2 := hGs.hasSum
    rw [hGs.tsum_prod' fun i => (hasSum_fintype _).summable] at h2
    convert h2 using 1
    rw [← h1.tsum_eq]
    refine tsum_congr fun q => ?_
    rw [tsum_fintype, Fintype.sum_bool]
    simp only [hG, ite_true, Bool.false_eq_true, ite_false]
    have e : c (q.1 + q.2) * ((q.1 + q.2).choose q.1 : ℂ) * (φ z ^ q.1 * ψ w ^ q.2) =
        (C q : ℂ) * ((ph (c (q.1 + q.2)) * (φ z / ρ) ^ q.1) * (ψ w / ρ) ^ q.2) := by
      have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
      simp only [C]
      conv_lhs => rw [← ph_mul (c (q.1 + q.2))]
      push_cast
      rw [div_pow, div_pow, pow_add]
      field_simp
    rw [e, Complex.re_ofReal_mul, Complex.mul_re]
    ring

end CriticalFK.P129
