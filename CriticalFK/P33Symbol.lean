import CriticalFK.P33Defs
import CriticalFK.P33Sums
import CriticalFK.P33Inversion
import Mathlib.Algebra.BigOperators.Group.Finset.Interval

/-! The one-side characteristic function and its behaviour at zero. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal BigOperators
namespace CriticalFK.P33

/-- `Σ_d w_d exp(i θ d)`; its value at zero is `1/2`. -/
def symb (w : ℤ → ℝ) (θ : ℝ) : ℂ := ∑' d : ℤ, (w d : ℂ) * ph (θ * d)

lemma re_ph (x : ℝ) : (ph x).re = Real.cos x := Complex.exp_ofReal_mul_I_re x
lemma im_ph (x : ℝ) : (ph x).im = Real.sin x := Complex.exp_ofReal_mul_I_im x

variable {w : ℤ → ℝ}

lemma LogTail.summable_symb (h : LogTail w) (θ : ℝ) :
    Summable (fun d : ℤ => (w d : ℂ) * ph (θ * d)) :=
  h.total.summable.of_norm_bounded (fun d => by simp [abs_of_nonneg (h.nonneg d)])

lemma LogTail.hasSum_ofReal (h : LogTail w) : HasSum (fun d : ℤ => (w d : ℂ)) (1 / 2 : ℂ) := by
  have := Complex.hasSum_ofReal.2 h.total
  simpa using this

lemma LogTail.hasSum_defect (h : LogTail w) (θ : ℝ) :
    HasSum (fun k : ℕ => ((w (k : ℤ) : ℂ) - w (k : ℤ) * ph (θ * (k : ℤ))) +
      ((w (-(k : ℤ)) : ℂ) - w (-(k : ℤ)) * ph (θ * (-(k : ℤ) : ℤ)))) (1 / 2 - symb w θ) := by
  have h2 := (h.hasSum_ofReal.sub (h.summable_symb θ).hasSum).nat_add_neg
  have h3 := h2
  simp only [Int.cast_zero, mul_zero, ph_zero, mul_one, sub_self, add_zero] at h3
  exact h3

lemma LogTail.hasSum_re (h : LogTail w) (θ : ℝ) :
    HasSum (fun k : ℕ => (w k + w (-(k : ℤ))) * (1 - Real.cos (θ * k))) (1 / 2 - symb w θ).re := by
  convert ((Complex.hasSum_iff _ _).1 (h.hasSum_defect θ)).1 using 1
  funext k
  simp only [Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.ofReal_re, re_ph]
  push_cast
  rw [mul_neg, Real.cos_neg]; ring

lemma LogTail.hasSum_im (h : LogTail w) (θ : ℝ) :
    HasSum (fun k : ℕ => -((w k - w (-(k : ℤ))) * Real.sin (θ * k))) (1 / 2 - symb w θ).im := by
  convert ((Complex.hasSum_iff _ _).1 (h.hasSum_defect θ)).2 using 1
  funext k
  simp only [Complex.add_im, Complex.sub_im, Complex.im_ofReal_mul, Complex.ofReal_im, im_ph]
  push_cast
  rw [mul_neg, Real.sin_neg]; ring

lemma ell_pos {k : ℕ} (hk : 2 ≤ k) : 0 < ell k :=
  div_pos (Real.log_pos (by exact_mod_cast hk)) (by positivity)

/-- The tail equivalence as a small multiple of `ell`. -/
lemma tail_close {u : ℕ → ℝ}
    (hu : Tendsto (fun k : ℕ => u k / (Real.log k / (Real.pi ^ 2 * (k : ℝ) ^ 2))) atTop (𝓝 1))
    {η : ℝ} (hη : 0 < η) : ∃ N : ℕ, ∀ k ≥ N, |u k - ell k / Real.pi ^ 2| ≤ η * ell k := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hu η hη
  refine ⟨max N 2, fun k hk => ?_⟩
  have h1 := hN k (le_of_max_le_left hk)
  have hl := ell_pos (le_of_max_le_right hk)
  have he : Real.log k / (Real.pi ^ 2 * (k : ℝ) ^ 2) = ell k / Real.pi ^ 2 := by
    unfold ell; rw [div_div, mul_comm]
  have hpi : 1 ≤ Real.pi ^ 2 := by nlinarith [Real.two_le_pi]
  rw [he, Real.dist_eq] at h1
  have hq : 0 < ell k / Real.pi ^ 2 := by positivity
  have : u k - ell k / Real.pi ^ 2 = (u k / (ell k / Real.pi ^ 2) - 1) * (ell k / Real.pi ^ 2) := by
    field_simp
  rw [this, abs_mul, abs_of_pos hq]
  calc _ ≤ η * (ell k / Real.pi ^ 2) := by gcongr
    _ ≤ η * ell k := by gcongr; exact div_le_self hl.le hpi

/-- Weights which are `o(log k/k²)` give `o(θ log(1/θ))`. -/
lemma small_weight_sum {r : ℕ → ℝ} (hr : ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ k ≥ N, |r k| ≤ η * ell k)
    {g : ℝ → ℕ → ℝ} (hg : ∀ θ k, 0 < θ → |g θ k| ≤ 2 * min ((θ * k) ^ 2) 1) {η : ℝ} (hη : 0 < η) :
    ∃ θ₀ : ℝ, 0 < θ₀ ∧ ∀ θ, 0 < θ → θ ≤ θ₀ →
      Summable (fun k => r k * g θ k) ∧ |∑' k, r k * g θ k| ≤ η * (θ * Real.log (1 / θ)) := by
  obtain ⟨N, hN⟩ := hr (η / 64) (by positivity)
  set B := ∑ k ∈ Finset.range N, |r k| * (2 * (k : ℝ) ^ 2) with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun k _ => by positivity
  refine ⟨min (Real.exp (-1)) (η / 2 / (B + 1)), by positivity, fun θ h0 h1 => ?_⟩
  have h2 : θ ≤ Real.exp (-1) := h1.trans (min_le_left _ _)
  have h3 : θ * (B + 1) ≤ η / 2 := by
    rw [← le_div_iff₀ (by positivity)]; exact h1.trans (min_le_right _ _)
  have hL : 1 ≤ Real.log (1 / θ) := by
    rw [one_div, Real.log_inv]
    have := Real.log_le_log h0 h2
    rw [Real.log_exp] at this; linarith
  obtain ⟨hs, hb⟩ := sum_ell_min_le h0 h2
  let f : ℕ → ℝ := fun k => if k ∈ Finset.range N then θ ^ 2 * (|r k| * (2 * (k : ℝ) ^ 2)) else 0
  have hf : HasSum f (θ ^ 2 * B) := by
    have := hasSum_sum_of_ne_finset_zero (f := f) (s := Finset.range N)
      (L := SummationFilter.unconditional ℕ)
      (fun k hk => by simp only [f]; rw [ite_eq_right hk])
    convert this using 1
    rw [hB, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k hk => by simp only [f]; rw [ite_eq_left hk]
  have hbd : ∀ k, ‖r k * g θ k‖ ≤ η / 32 * (ell k * min ((θ * k) ^ 2) 1) + f k := by
    intro k
    have hm : 0 ≤ min ((θ * k) ^ 2) 1 := le_min (by positivity) zero_le_one
    rw [Real.norm_eq_abs, abs_mul]
    by_cases hk : k ∈ Finset.range N
    · have : f k = θ ^ 2 * (|r k| * (2 * (k : ℝ) ^ 2)) := by simp only [f]; rw [ite_eq_left hk]
      rw [this]
      have h5 : |g θ k| ≤ 2 * (θ * k) ^ 2 :=
        (hg θ k h0).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
      have h6 := mul_le_mul_of_nonneg_left h5 (abs_nonneg (r k))
      have h7 : 0 ≤ η / 32 * (ell k * min ((θ * k) ^ 2) 1) :=
        mul_nonneg (by positivity) (mul_nonneg (ell_nonneg k) hm)
      calc _ ≤ |r k| * (2 * (θ * k) ^ 2) := h6
        _ = θ ^ 2 * (|r k| * (2 * (k : ℝ) ^ 2)) := by ring
        _ ≤ _ := by linarith
    · have : f k = 0 := by simp only [f]; rw [ite_eq_right hk]
      rw [this, add_zero]
      have h5 := hN k (by simpa using hk)
      calc |r k| * |g θ k| ≤ (η / 64 * ell k) * (2 * min ((θ * k) ^ 2) 1) :=
            mul_le_mul h5 (hg θ k h0) (abs_nonneg _)
              (mul_nonneg (by positivity) (ell_nonneg k))
        _ = _ := by ring
  have hS := (hs.hasSum.mul_left (η / 32)).add hf
  refine ⟨hS.summable.of_norm_bounded hbd, ?_⟩
  have := tsum_of_norm_bounded hS hbd
  rw [Real.norm_eq_abs] at this
  refine this.trans ?_
  have h8 : θ ^ 2 * B ≤ θ * (η / 2) := by nlinarith
  have h9 : θ * (η / 2) ≤ η / 2 * (θ * Real.log (1 / θ)) := by
    nlinarith [mul_pos h0 hη]
  have h10 : η / 32 * ∑' k : ℕ, ell k * min ((θ * k) ^ 2) 1 ≤
      η / 32 * (16 * (θ * Real.log (1 / θ))) := by gcongr
  nlinarith

/-- Real part: `θ log(1/θ)/π`. -/
theorem LogTail.defect_re (h : LogTail w) {η : ℝ} (hη : 0 < η) :
    ∃ θ₀ : ℝ, 0 < θ₀ ∧ ∀ θ, 0 < θ → θ ≤ θ₀ →
      |(1 / 2 - symb w θ).re - 1 / Real.pi * (θ * Real.log (1 / θ))| ≤
        η * (θ * Real.log (1 / θ)) := by
  have hpi := Real.pi_pos
  have hpi2 : 1 ≤ Real.pi ^ 2 := by nlinarith [Real.two_le_pi]
  obtain ⟨θ₁, h1, H1⟩ := small_weight_sum (r := fun k => (w k + w (-(k : ℤ))) - 2 / Real.pi ^ 2 * ell k)
    (g := fun θ k => 1 - Real.cos (θ * k)) (fun η hη => by
      obtain ⟨N, hN⟩ := tail_close h.right (half_pos hη)
      obtain ⟨M, hM⟩ := tail_close h.left (half_pos hη)
      refine ⟨max N M, fun k hk => ?_⟩
      have a1 := hN k (le_of_max_le_left hk)
      have a2 := hM k (le_of_max_le_right hk)
      calc _ = |(w k - ell k / Real.pi ^ 2) + (w (-(k : ℤ)) - ell k / Real.pi ^ 2)| := by
            congr 1; ring
        _ ≤ _ := (abs_add_le _ _).trans (by linarith))
    (fun θ k _ => by
      rw [abs_of_nonneg (by linarith [Real.cos_le_one (θ * k)])]
      exact one_sub_cos_le_min _) (half_pos hη)
  let θ₂ := min (Real.exp (-1)) (min (η / 8) (Real.exp (-(256 / η))))
  refine ⟨min θ₁ θ₂, by positivity, fun θ h0 hθ => ?_⟩
  have h2 : θ ≤ Real.exp (-1) := hθ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h3 : θ ≤ η / 8 := hθ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have h4 : θ ≤ Real.exp (-(256 / η)) :=
    hθ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hL : 256 / η ≤ Real.log (1 / θ) := by
    rw [one_div, Real.log_inv]
    have := Real.log_le_log h0 h4
    rw [Real.log_exp] at this; linarith
  obtain ⟨s1, b1⟩ := H1 θ h0 (hθ.trans (min_le_left _ _))
  obtain ⟨s2, b2⟩ := sum_ell_one_sub_cos h0 h2
  have hR : (1 / 2 - symb w θ).re = 2 / Real.pi ^ 2 * ∑' k : ℕ, ell k * (1 - Real.cos (θ * k)) +
      ∑' k : ℕ, ((w k + w (-(k : ℤ))) - 2 / Real.pi ^ 2 * ell k) * (1 - Real.cos (θ * k)) := by
    rw [← (h.hasSum_re θ).tsum_eq, ← tsum_mul_left, ← (s2.mul_left _).tsum_add s1]
    exact tsum_congr fun k => by ring
  set T := ∑' k : ℕ, ell k * (1 - Real.cos (θ * k))
  set Q := θ * Real.log (1 / θ)
  have hQ : 32 * θ ≤ η / 8 * Q := by
    have : 256 ≤ Real.log (1 / θ) * η := by rwa [div_le_iff₀ hη] at hL
    calc 32 * θ = θ * 256 / 8 := by ring
      _ ≤ θ * (Real.log (1 / θ) * η) / 8 := by gcongr
      _ = _ := by simp only [Q]; ring
  have hQ0 : 0 ≤ Q := by nlinarith
  have hQ1 : θ * Q ≤ η / 8 * Q := by gcongr
  rw [hR]
  have e : 2 / Real.pi ^ 2 * T + ∑' k : ℕ, ((w k + w (-(k : ℤ))) - 2 / Real.pi ^ 2 * ell k) *
        (1 - Real.cos (θ * k)) - 1 / Real.pi * Q =
      2 / Real.pi ^ 2 * (T - Real.pi / 2 * Q) + ∑' k : ℕ,
        ((w k + w (-(k : ℤ))) - 2 / Real.pi ^ 2 * ell k) * (1 - Real.cos (θ * k)) := by
    field_simp; ring
  rw [e]
  have h6 : |2 / Real.pi ^ 2 * (T - Real.pi / 2 * Q)| ≤ 2 * (η / 4 * Q) := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have : 2 / Real.pi ^ 2 ≤ 2 := div_le_self (by norm_num) hpi2
    have b3 : |T - Real.pi / 2 * Q| ≤ η / 4 * Q := b2.trans (by linarith)
    exact mul_le_mul this b3 (abs_nonneg _) (by norm_num)
  exact (abs_add_le _ _).trans (by linarith)

lemma sum_signed (K : ℕ) : ∑ k ∈ Finset.range (K + 1), (k : ℝ) * (w k - w (-(k : ℤ))) =
    ∑ d ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), (d : ℝ) * w d := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    rw [Finset.sum_Icc_succ_eq_add_endpoints]
    push_cast; ring

/-- Imaginary part: negligible, by the bounded truncated mean. -/
theorem LogTail.defect_im (h : LogTail w) {η : ℝ} (hη : 0 < η) :
    ∃ θ₀ : ℝ, 0 < θ₀ ∧ ∀ θ, 0 < θ → θ ≤ θ₀ →
      |(1 / 2 - symb w θ).im| ≤ η * (θ * Real.log (1 / θ)) := by
  obtain ⟨C, hC⟩ := h.drift
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  let ind : ℝ → ℕ → ℝ := fun θ k => if k ∈ Finset.range (⌊1 / θ⌋₊ + 1) then θ * k else 0
  obtain ⟨θ₁, h1, H1⟩ := small_weight_sum (r := fun k => w k - w (-(k : ℤ)))
    (g := fun θ k => Real.sin (θ * k) - ind θ k) (fun η hη => by
      obtain ⟨N, hN⟩ := tail_close h.right (half_pos hη)
      obtain ⟨M, hM⟩ := tail_close h.left (half_pos hη)
      refine ⟨max N M, fun k hk => ?_⟩
      have a1 := hN k (le_of_max_le_left hk)
      have a2 := hM k (le_of_max_le_right hk)
      calc _ = |(w k - ell k / Real.pi ^ 2) - (w (-(k : ℤ)) - ell k / Real.pi ^ 2)| := by
            congr 1; ring
        _ ≤ _ := (abs_sub _ _).trans (by linarith))
    (fun θ k h0 => by
      have hx : 0 ≤ θ * k := by positivity
      by_cases hk : k ∈ Finset.range (⌊1 / θ⌋₊ + 1)
      · simp only [ind]; rw [ite_eq_left hk]
        have h2 : (k : ℝ) ≤ 1 / θ := by
          rw [← Nat.le_floor_iff (by positivity)]
          exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        have h3 : θ * k ≤ 1 := by rwa [le_div_iff₀ h0, mul_comm] at h2
        rw [min_eq_left (by nlinarith), abs_sub_comm, abs_of_nonneg (by linarith [Real.sin_le hx])]
        rcases hx.eq_or_lt with hx0 | hx0
        · rw [← hx0]; simp
        · have := Real.sin_gt_sub_cube hx0
          nlinarith [mul_nonneg (sq_nonneg (θ * k)) (sub_nonneg.2 h3)]
      · simp only [ind]; rw [ite_eq_right hk, sub_zero]
        have h2 : 1 / θ < k := by
          rw [Finset.mem_range, not_lt] at hk
          exact Nat.lt_of_floor_lt hk
        have h3 : 1 < θ * k := by rwa [div_lt_iff₀ h0, mul_comm] at h2
        rw [min_eq_right (by nlinarith)]
        linarith [Real.abs_sin_le_one (θ * k)]) (half_pos hη)
  refine ⟨min θ₁ (Real.exp (-(2 * C / η))), by positivity, fun θ h0 hθ => ?_⟩
  obtain ⟨s1, b1⟩ := H1 θ h0 (hθ.trans (min_le_left _ _))
  have h4 : θ ≤ Real.exp (-(2 * C / η)) := hθ.trans (min_le_right _ _)
  have hL : 2 * C / η ≤ Real.log (1 / θ) := by
    rw [one_div, Real.log_inv]
    have := Real.log_le_log h0 h4
    rw [Real.log_exp] at this; linarith
  set K := ⌊1 / θ⌋₊
  have hf : HasSum (fun k : ℕ => (w k - w (-(k : ℤ))) * ind θ k)
      (θ * ∑ k ∈ Finset.range (K + 1), (k : ℝ) * (w k - w (-(k : ℤ)))) := by
    have := hasSum_sum_of_ne_finset_zero (f := fun k : ℕ => (w k - w (-(k : ℤ))) * ind θ k)
      (s := Finset.range (K + 1)) (L := SummationFilter.unconditional ℕ) (fun k hk => by simp only [ind]; rw [ite_eq_right hk, mul_zero])
    convert this using 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k hk => by simp only [ind]; rw [ite_eq_left hk]; ring
  have hI : (1 / 2 - symb w θ).im = -(θ * ∑ k ∈ Finset.range (K + 1),
      (k : ℝ) * (w k - w (-(k : ℤ))) +
      ∑' k : ℕ, (w k - w (-(k : ℤ))) * (Real.sin (θ * k) - ind θ k)) := by
    have := (hf.add s1.hasSum).neg
    rw [← (h.hasSum_im θ).tsum_eq, ← this.tsum_eq]
    exact tsum_congr fun k => by ring
  rw [hI, abs_neg, sum_signed]
  refine (abs_add_le _ _).trans ?_
  have h5 : |θ * ∑ d ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), (d : ℝ) * w d| ≤
      η / 2 * (θ * Real.log (1 / θ)) := by
    rw [abs_mul, abs_of_pos h0]
    have : 2 * C ≤ Real.log (1 / θ) * η := by rwa [div_le_iff₀ hη] at hL
    calc _ ≤ θ * C := by gcongr; exact hC K
      _ ≤ θ * (Real.log (1 / θ) * η / 2) := by gcongr; linarith
      _ = _ := by ring
  linarith

end CriticalFK.P33
