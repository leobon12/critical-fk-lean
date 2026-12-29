import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Sums of `log k / k²` against functions of `θ k` as `θ ↓ 0`. -/
noncomputable section
open Filter Set
open scoped Topology BigOperators
namespace CriticalFK.P33

/-- The logarithmic weight; zero at `k = 0, 1`. -/
def ell (k : ℕ) : ℝ := Real.log k / (k : ℝ) ^ 2

lemma ell_nonneg (k : ℕ) : 0 ≤ ell k := by
  unfold ell
  rcases Nat.eq_zero_or_pos k with rfl | h
  · simp
  · exact div_nonneg (Real.log_nonneg (by exact_mod_cast h)) (by positivity)

/-- Majorant kernel. -/
def ker (x : ℝ) : ℝ := x ^ 2 / (Real.sqrt x * (1 + Real.sqrt x) ^ 2)

lemma ker_nonneg {x : ℝ} : 0 ≤ ker x := by unfold ker; positivity

/-- `min(x²,1)(1+|log x|) ≤ 8 ker x`. -/
lemma min_log_le_ker {x : ℝ} (hx : 0 < x) : min (x ^ 2) 1 * (1 + |Real.log x|) ≤ 8 * ker x := by
  obtain ⟨y, hy, rfl⟩ : ∃ y : ℝ, 0 < y ∧ x = y ^ 2 :=
    ⟨Real.sqrt x, Real.sqrt_pos.2 hx, (Real.sq_sqrt hx.le).symm⟩
  have hs : Real.sqrt (y ^ 2) = y := Real.sqrt_sq hy.le
  have hk : ker (y ^ 2) = y ^ 3 / (1 + y) ^ 2 := by
    unfold ker; rw [hs]; field_simp
  rw [hk, Real.log_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  push_cast
  rcases le_total y 1 with h1 | h1
  · have hl : |2 * Real.log y| ≤ 2 * (y⁻¹ - 1) := by
      rw [abs_of_nonpos (by nlinarith [Real.log_nonpos hy.le h1])]
      have := Real.log_le_sub_one_of_pos (inv_pos.2 hy)
      rw [Real.log_inv] at this
      linarith
    have hm : min ((y ^ 2) ^ 2) 1 ≤ y ^ 4 := (min_le_left _ _).trans (by ring_nf; rfl)
    have h4 : (1 + y) ^ 2 ≤ 4 := by nlinarith
    calc min ((y ^ 2) ^ 2) 1 * (1 + |2 * Real.log y|) * (1 + y) ^ 2
        ≤ y ^ 4 * (1 + 2 * (y⁻¹ - 1)) * 4 := by
          have : 0 ≤ 1 + 2 * (y⁻¹ - 1) := by
            have := (abs_nonneg (2 * Real.log y)).trans hl
            linarith
          gcongr
      _ = 4 * y ^ 3 * (2 - y) := by field_simp; ring
      _ ≤ 8 * y ^ 3 := by nlinarith [pow_pos hy 3, pow_pos hy 4]
  · have hl : |2 * Real.log y| ≤ 2 * (y - 1) := by
      rw [abs_of_nonneg (by nlinarith [Real.log_nonneg h1])]
      linarith [Real.log_le_sub_one_of_pos hy]
    have h4 : (1 + y) ^ 2 ≤ 4 * y ^ 2 := by nlinarith
    calc min ((y ^ 2) ^ 2) 1 * (1 + |2 * Real.log y|) * (1 + y) ^ 2
        ≤ 1 * (1 + 2 * (y - 1)) * (4 * y ^ 2) := by
          have : 0 ≤ 1 + 2 * (y - 1) := by linarith
          have hm := min_le_right ((y ^ 2) ^ 2) (1 : ℝ)
          gcongr
      _ ≤ 8 * y ^ 3 := by nlinarith [pow_pos hy 2, pow_pos hy 3]

/-- Telescoping function. -/
def tele (x : ℝ) : ℝ := Real.sqrt x / (1 + Real.sqrt x)

lemma tele_le_one (x : ℝ) : tele x ≤ 1 := by
  unfold tele
  have := Real.sqrt_nonneg x
  rw [div_le_one (by positivity)]; linarith

lemma tele_step {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    (b - a) * (ker b / b ^ 2) ≤ 2 * (tele b - tele a) := by
  have hb : 0 < b := ha.trans_lt hab
  set u := Real.sqrt a
  set v := Real.sqrt b
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hv : 0 < v := Real.sqrt_pos.2 hb
  have huv : u < v := Real.sqrt_lt_sqrt ha hab
  have ea : a = u ^ 2 := (Real.sq_sqrt ha).symm
  have eb : b = v ^ 2 := (Real.sq_sqrt hb.le).symm
  have h1 : ker b / b ^ 2 = 1 / (v * (1 + v) ^ 2) := by
    unfold ker
    change b ^ 2 / (v * (1 + v) ^ 2) / b ^ 2 = _
    field_simp
  have h2 : tele b - tele a = (v - u) / ((1 + u) * (1 + v)) := by
    unfold tele
    change v / (1 + v) - u / (1 + u) = _
    field_simp; ring
  rw [h1, h2, ea, eb, mul_one_div, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  have h3 : 0 < v - u := by linarith
  have h4 : (v + u) * (1 + u) ≤ 2 * (v * (1 + v)) := by nlinarith
  calc (v ^ 2 - u ^ 2) * ((1 + u) * (1 + v)) = (v - u) * (1 + v) * ((v + u) * (1 + u)) := by ring
    _ ≤ (v - u) * (1 + v) * (2 * (v * (1 + v))) := by gcongr
    _ = 2 * (v - u) * (v * (1 + v) ^ 2) := by ring

/-- The basic summable majorant, with its sum. -/
lemma sum_ker_le {θ : ℝ} (hθ : 0 < θ) :
    Summable (fun k : ℕ => ker (θ * k) / (k : ℝ) ^ 2) ∧
      ∑' k : ℕ, ker (θ * k) / (k : ℝ) ^ 2 ≤ 2 * θ := by
  have hn : ∀ k : ℕ, 0 ≤ ker (θ * k) / (k : ℝ) ^ 2 := fun k => div_nonneg ker_nonneg (by positivity)
  have hp : ∀ N : ℕ, ∑ k ∈ Finset.range (N + 1), ker (θ * k) / (k : ℝ) ^ 2 ≤ 2 * θ * tele (θ * N) := by
    intro N
    induction N with
    | zero => simp [ker, tele]
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have hs := tele_step (a := θ * N) (b := θ * (N + 1 : ℕ)) (by positivity)
        (by push_cast; nlinarith)
      have he : ker (θ * (N + 1 : ℕ)) / ((N + 1 : ℕ) : ℝ) ^ 2 =
          θ * ((θ * (N + 1 : ℕ) - θ * N) * (ker (θ * (N + 1 : ℕ)) / (θ * (N + 1 : ℕ)) ^ 2)) := by
        have : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        rw [show θ * ((N + 1 : ℕ) : ℝ) - θ * N = θ by push_cast; ring]
        field_simp
      rw [he]
      nlinarith [mul_le_mul_of_nonneg_left hs hθ.le]
  have hb : ∀ s : Finset ℕ, ∑ k ∈ s, ker (θ * k) / (k : ℝ) ^ 2 ≤ 2 * θ := by
    intro s
    obtain ⟨N, hN⟩ := s.exists_nat_subset_range
    calc _ ≤ ∑ k ∈ Finset.range (N + 1), ker (θ * k) / (k : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (hN.trans (Finset.range_mono (Nat.le_succ N))) (fun k _ _ => hn k)
      _ ≤ 2 * θ * tele (θ * N) := hp N
      _ ≤ 2 * θ := by nlinarith [tele_le_one (θ * N)]
  exact ⟨summable_of_sum_le hn hb, Real.tsum_le_of_sum_le hn hb⟩

/-- `log k = log(1/θ) + log(θ k)` turns the weight into the majorant. -/
lemma ell_mul_min_le {θ : ℝ} (hθ : 0 < θ) (h1 : θ ≤ Real.exp (-1)) (k : ℕ) :
    ell k * min ((θ * k) ^ 2) 1 ≤ 8 * Real.log (1 / θ) * (ker (θ * k) / (k : ℝ) ^ 2) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [ell]
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hx : 0 < θ * k := by positivity
  have hL : 1 ≤ Real.log (1 / θ) := by
    rw [one_div, Real.log_inv]
    have := Real.log_le_log hθ h1
    rw [Real.log_exp] at this; linarith
  have hlog : Real.log k ≤ Real.log (1 / θ) * (1 + |Real.log (θ * k)|) := by
    have : Real.log k = Real.log (1 / θ) + Real.log (θ * k) := by
      rw [Real.log_mul hθ.ne' hk'.ne', one_div, Real.log_inv]; ring
    rw [this]
    nlinarith [le_abs_self (Real.log (θ * k)), abs_nonneg (Real.log (θ * k))]
  have hm : 0 ≤ min ((θ * k) ^ 2) 1 := le_min (by positivity) zero_le_one
  calc ell k * min ((θ * k) ^ 2) 1 = Real.log k * min ((θ * k) ^ 2) 1 / (k : ℝ) ^ 2 := by
        unfold ell; ring
    _ ≤ Real.log (1 / θ) * (min ((θ * k) ^ 2) 1 * (1 + |Real.log (θ * k)|)) / (k : ℝ) ^ 2 := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        nlinarith [mul_le_mul_of_nonneg_right hlog hm]
    _ ≤ Real.log (1 / θ) * (8 * ker (θ * k)) / (k : ℝ) ^ 2 := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left (min_log_le_ker hx) (by linarith)
    _ = _ := by ring

/-- The upper bound for the weight against `min(x²,1)`. -/
lemma sum_ell_min_le {θ : ℝ} (hθ : 0 < θ) (h1 : θ ≤ Real.exp (-1)) :
    Summable (fun k : ℕ => ell k * min ((θ * k) ^ 2) 1) ∧
      ∑' k : ℕ, ell k * min ((θ * k) ^ 2) 1 ≤ 16 * (θ * Real.log (1 / θ)) := by
  obtain ⟨hs, hb⟩ := sum_ker_le hθ
  have hs' := hs.mul_left (8 * Real.log (1 / θ))
  have hn : ∀ k : ℕ, 0 ≤ ell k * min ((θ * k) ^ 2) 1 := fun k =>
    mul_nonneg (ell_nonneg k) (le_min (by positivity) zero_le_one)
  have hsum := Summable.of_nonneg_of_le hn (ell_mul_min_le hθ h1) hs'
  refine ⟨hsum, (hsum.tsum_le_tsum (ell_mul_min_le hθ h1) hs').trans ?_⟩
  rw [tsum_mul_left]
  have hL : 0 ≤ Real.log (1 / θ) := by
    rw [one_div, Real.log_inv]
    have := Real.log_le_log hθ h1
    rw [Real.log_exp] at this; linarith
  nlinarith [mul_le_mul_of_nonneg_left hb hL]

lemma hasSum_one_sub_cos {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 2 * Real.pi) :
    HasSum (fun k : ℕ => (1 - Real.cos (θ * k)) / (k : ℝ) ^ 2) (Real.pi * θ / 2 - θ ^ 2 / 4) := by
  have hb : ∀ x : ℝ, (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli 2)).eval x =
      x ^ 2 - x + 1 / 6 := by
    intro x
    simp [Polynomial.bernoulli, Finset.sum_range_succ, bernoulli_eq_bernoulli'_of_ne_one,
      bernoulli'_two, bernoulli_one, Polynomial.eval_add, Polynomial.map_add]
    ring
  have hx : θ / (2 * Real.pi) ∈ Icc (0 : ℝ) 1 := by
    constructor
    · positivity
    · rw [div_le_one (by positivity)]; exact h1
  have hA := hasSum_one_div_nat_pow_mul_cos (k := 1) one_ne_zero hx
  have hB := hasSum_one_div_nat_pow_mul_cos (k := 1) one_ne_zero (x := 0) (by simp)
  have hf : (fun k : ℕ => (1 - Real.cos (θ * k)) / (k : ℝ) ^ 2) = fun k : ℕ =>
      1 / (k : ℝ) ^ (2 * 1) * Real.cos (2 * Real.pi * k * 0) -
        1 / (k : ℝ) ^ (2 * 1) * Real.cos (2 * Real.pi * k * (θ / (2 * Real.pi))) := by
    funext k
    rw [show 2 * Real.pi * (k : ℝ) * (θ / (2 * Real.pi)) = θ * k by field_simp]
    simp only [mul_zero, Real.cos_zero, mul_one]
    ring
  have hv : Real.pi * θ / 2 - θ ^ 2 / 4 =
      (-1) ^ (1 + 1) * (2 * Real.pi) ^ (2 * 1) / 2 / ((2 * 1).factorial : ℝ) *
        (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * 1))).eval 0 -
      (-1) ^ (1 + 1) * (2 * Real.pi) ^ (2 * 1) / 2 / ((2 * 1).factorial : ℝ) *
        (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * 1))).eval
          (θ / (2 * Real.pi)) := by
    rw [show 2 * 1 = 2 from rfl, hb, hb]
    norm_num [Nat.factorial]
    field_simp
    ring
  rw [hf, hv]
  exact hB.sub hA

lemma one_sub_cos_le_min (x : ℝ) : 1 - Real.cos x ≤ 2 * min (x ^ 2) 1 := by
  rcases le_total (x ^ 2) 1 with h | h
  · rw [min_eq_left h]
    nlinarith [Real.one_sub_sq_div_two_le_cos (x := x), sq_nonneg x]
  · rw [min_eq_right h]
    linarith [Real.neg_one_le_cos x]

/-- The exact logarithmic asymptotics with its error term. -/
lemma sum_ell_one_sub_cos {θ : ℝ} (hθ : 0 < θ) (h1 : θ ≤ Real.exp (-1)) :
    Summable (fun k : ℕ => ell k * (1 - Real.cos (θ * k))) ∧
    |∑' k : ℕ, ell k * (1 - Real.cos (θ * k)) - Real.pi / 2 * (θ * Real.log (1 / θ))| ≤
      32 * θ + θ * (θ * Real.log (1 / θ)) := by
  have h1' : θ ≤ 1 := h1.trans (Real.exp_le_one_iff.2 (by norm_num))
  have hc := hasSum_one_sub_cos hθ.le (by linarith [Real.two_le_pi])
  obtain ⟨hs, hb⟩ := sum_ker_le hθ
  have hL : 0 ≤ Real.log (1 / θ) := by
    rw [one_div, Real.log_inv]
    linarith [Real.log_nonpos hθ.le h1']
  let r : ℕ → ℝ := fun k => (1 - Real.cos (θ * k)) / (k : ℝ) ^ 2 * Real.log (θ * k)
  have hr : ∀ k : ℕ, ‖r k‖ ≤ 16 * (ker (θ * k) / (k : ℝ) ^ 2) := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [r, ker]
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have h0 : 0 ≤ 1 - Real.cos (θ * k) := by linarith [Real.cos_le_one (θ * k)]
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg h0, abs_of_pos (by positivity : (0:ℝ) < (k:ℝ)^2)]
    calc (1 - Real.cos (θ * k)) / (k : ℝ) ^ 2 * |Real.log (θ * k)|
        ≤ 2 * min ((θ * k) ^ 2) 1 / (k : ℝ) ^ 2 * (1 + |Real.log (θ * k)|) := by
          apply mul_le_mul _ (by linarith) (abs_nonneg _)
            (div_nonneg (by positivity) (by positivity))
          exact div_le_div_of_nonneg_right (one_sub_cos_le_min _) (by positivity)
      _ = 2 * (min ((θ * k) ^ 2) 1 * (1 + |Real.log (θ * k)|)) / (k : ℝ) ^ 2 := by ring
      _ ≤ 2 * (8 * ker (θ * k)) / (k : ℝ) ^ 2 := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left (min_log_le_ker (by positivity)) (by norm_num)
      _ = _ := by ring
  have hrs : Summable r := (hs.mul_left 16).of_norm_bounded hr
  have hrb : |∑' k : ℕ, r k| ≤ 32 * θ := by
    have := tsum_of_norm_bounded (hs.mul_left 16).hasSum hr
    rw [tsum_mul_left, Real.norm_eq_abs] at this
    linarith
  have he : (fun k : ℕ => ell k * (1 - Real.cos (θ * k))) =
      fun k : ℕ => Real.log (1 / θ) * ((1 - Real.cos (θ * k)) / (k : ℝ) ^ 2) + r k := by
    funext k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [ell, r]
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have : Real.log k = Real.log (1 / θ) + Real.log (θ * k) := by
      rw [Real.log_mul hθ.ne' hk'.ne', one_div, Real.log_inv]; ring
    simp only [ell, r, this]; ring
  have hsum := (hc.mul_left (Real.log (1 / θ))).add hrs.hasSum
  rw [he]
  refine ⟨hsum.summable, ?_⟩
  rw [hsum.tsum_eq]
  have hq : 0 ≤ θ * (θ * Real.log (1 / θ)) := by positivity
  calc |Real.log (1 / θ) * (Real.pi * θ / 2 - θ ^ 2 / 4) + ∑' k : ℕ, r k -
        Real.pi / 2 * (θ * Real.log (1 / θ))|
      = |∑' k : ℕ, r k + -(θ * (θ * Real.log (1 / θ)) / 4)| := by congr 1; ring
    _ ≤ |∑' k : ℕ, r k| + |-(θ * (θ * Real.log (1 / θ)) / 4)| := abs_add_le _ _
    _ ≤ _ := by rw [abs_neg, abs_of_nonneg (a := θ * (θ * Real.log (1 / θ)) / 4) (by linarith)]; linarith

end CriticalFK.P33
