import CriticalFK.S03DefsUnits
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Elementary inequalities for the choice of the scale `q` with `θ = (log q)²/q²`. -/
noncomputable section
open Set
namespace CriticalFK.P83
open CriticalFK.S03

lemma log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2*√x := by
  have h := Real.log_le_self (Real.sqrt_nonneg x)
  rw [Real.log_sqrt hx.le] at h; linarith

/-- Stretched exponential decay beats every power. -/
lemma decay (a c : ℝ) (hc : 0 < c) : ∃ D : ℝ, 0 < D ∧ ∀ (R E : ℝ), 1 ≤ R →
    c*√R/(1+Real.log R/2) ≤ E → Real.exp (-E) ≤ D*R^(-(a/2)) := by
  obtain ⟨n, hn⟩ := exists_nat_ge (2*a)
  refine ⟨n.factorial*(3/c)^n, by positivity, fun R E hR hE => ?_⟩
  have hR0 : 0 < R := by linarith
  set w := √(√R) with hw
  have hs1 : 1 ≤ √R := Real.one_le_sqrt.mpr hR
  have hw1 : 1 ≤ w := Real.one_le_sqrt.mpr hs1
  have hw0 : 0 < w := by linarith
  have hw2 : w^2 = √R := Real.sq_sqrt (Real.sqrt_nonneg R)
  have hw4 : w^4 = R := by
    have : w^4 = (w^2)^2 := by ring
    rw [this, hw2, Real.sq_sqrt hR0.le]
  have hl0 : 0 ≤ Real.log R := Real.log_nonneg hR
  have hl : Real.log R ≤ 4*w := by
    have h := log_le_two_sqrt (x := √R) (by linarith)
    rw [Real.log_sqrt hR0.le] at h
    change Real.log R/2 ≤ 2*w at h; linarith
  have hE' : c/3*w ≤ E := by
    refine le_trans ?_ hE
    rw [le_div_iff₀ (by linarith), ← hw2]
    have : 1 + Real.log R/2 ≤ 3*w := by linarith
    calc c/3*w*(1+Real.log R/2) ≤ c/3*w*(3*w) := by gcongr
      _ = c*w^2 := by ring
  have h1 := Real.pow_div_factorial_le_exp (c/3*w) (by positivity) n
  have h2 : Real.exp (-E) ≤ (Real.exp (c/3*w))⁻¹ := by
    rw [← Real.exp_neg]; exact Real.exp_le_exp.mpr (by linarith)
  have h3 : (Real.exp (c/3*w))⁻¹ ≤ ((c/3*w)^n/n.factorial)⁻¹ := by gcongr
  have h4 : R^(a/2) ≤ w^n := by
    calc R^(a/2) = w^(2*a) := by
          rw [← hw4, ← Real.rpow_natCast, ← Real.rpow_mul hw0.le]; congr 1; push_cast; ring
      _ ≤ w^(n:ℝ) := Real.rpow_le_rpow_of_exponent_le hw1 hn
      _ = w^n := Real.rpow_natCast _ _
  calc Real.exp (-E) ≤ ((c/3*w)^n/n.factorial)⁻¹ := h2.trans h3
    _ = n.factorial*(3/c)^n*(w^n)⁻¹ := by rw [mul_pow, inv_div, div_pow, div_pow]; field_simp
    _ ≤ n.factorial*(3/c)^n*(R^(a/2))⁻¹ := by gcongr
    _ = _ := by rw [Real.rpow_neg hR0.le]

lemma one_sub_pow_le {y : ℝ} (hy : y ≤ 1) (T : ℕ) : (1-y)^T ≤ Real.exp (-(y*T)) := by
  calc (1-y)^T ≤ (Real.exp (-y))^T :=
        pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-y)]) T
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring

/-- The number of steps is at least half its real value. -/
lemma floor_half {x : ℝ} (hx : 1 ≤ x) : x/2 ≤ (⌊x⌋₊ : ℝ) := by
  have h1 := Nat.lt_floor_add_one x
  have h2 : (1:ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast (Nat.one_le_floor_iff x).mpr hx
  linarith

lemma one_le_div_log {s : ℝ} (hs : 1 < s) : 1 ≤ s/Real.log s := by
  rw [le_div_iff₀ (Real.log_pos hs), one_mul]
  exact Real.log_le_self (by linarith)

lemma one_le_log {q : ℝ} (hq : 3 ≤ q) : 1 ≤ Real.log q := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith [Real.exp_one_lt_three]

/-- Comparison of the frequency `log² q/q²` with the volume unit at perimeters in `[q,2q]`. -/
lemma window_freq {q : ℝ} (hq : 3 ≤ q) {i : ℕ} (h1 : q ≤ i) (h2 : (i:ℝ) ≤ 2*q) :
    v i/4 ≤ Real.log q^2/q^2 ∧ Real.log q^2/q^2 ≤ 4*v i := by
  have hq0 : 0 < q := by linarith
  have hi0 : (0:ℝ) < i := by linarith
  have l1 := one_le_log hq
  have l2 : Real.log q ≤ Real.log i := Real.log_le_log hq0 h1
  have l3 : Real.log i ≤ 2*Real.log q := by
    have : 2*Real.log q = Real.log (q^2) := by rw [Real.log_pow]; norm_num
    rw [this]; exact Real.log_le_log hi0 (by nlinarith)
  unfold v
  constructor
  · calc Real.log i^2/(i:ℝ)^2/4 ≤ (2*Real.log q)^2/q^2/4 := by gcongr
      _ = _ := by ring
  · calc Real.log q^2/q^2 = 4*(Real.log q^2/(2*q)^2) := by field_simp; ring
      _ ≤ 4*(Real.log i^2/(i:ℝ)^2) := by gcongr

/-- Every small positive frequency is attained at a scale beyond `q₀`. -/
lemma exists_scale {q₀ θ : ℝ} (hq : 3 ≤ q₀) (h0 : 0 < θ)
    (h1 : θ ≤ Real.log q₀^2/q₀^2) : ∃ q, q₀ ≤ q ∧ Real.log q^2/q^2 = θ := by
  set M := max q₀ (4/θ)
  have hM : q₀ ≤ M := le_max_left _ _
  have hM0 : 0 < M := by linarith
  have hc : ContinuousOn (fun q : ℝ => Real.log q^2/q^2) (Icc q₀ M) := by
    intro x hx
    have : x ≠ 0 := by have := hx.1; intro h; linarith
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := simp [this]))
  have hl : Real.log M^2/M^2 ≤ θ := by
    have a1 := log_le_two_sqrt hM0
    have a2 : 0 ≤ Real.log M := by linarith [one_le_log (hq.trans hM)]
    have a3 : Real.log M^2 ≤ 4*M := by
      calc Real.log M^2 ≤ (2*√M)^2 := by gcongr
        _ = 4*M := by rw [mul_pow, Real.sq_sqrt hM0.le]; norm_num
    rw [div_le_iff₀ (by positivity)]
    have a4 : 4 ≤ θ*M := by
      have : 4/θ ≤ M := le_max_right _ _
      rwa [div_le_iff₀ h0, mul_comm] at this
    nlinarith
  obtain ⟨q, hq1, hq2⟩ := intermediate_value_Icc' hM hc ⟨hl, h1⟩
  exact ⟨q, hq1.1, hq2⟩

/-- Frequencies above `10⁴ v p` have scale at most `p/100`. -/
lemma scale_small {q : ℝ} (hq : 3 ≤ q) {p : ℕ} (hp : 3 ≤ p)
    (h : 10000*v p ≤ Real.log q^2/q^2) : 100*q ≤ p := by
  have hp3 : (3:ℝ) ≤ p := by exact_mod_cast hp
  have hq0 : 0 < q := by linarith
  have hp0 : (0:ℝ) < p := by linarith
  have l1 := one_le_log hq
  have l2 := one_le_log hp3
  have h1 : 100*(Real.log p/p) ≤ Real.log q/q := by
    refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
    calc (100*(Real.log p/p))^2 = 10000*v p := by unfold v; ring
      _ ≤ _ := h
      _ = _ := by ring
  by_contra hn
  push Not at hn
  rcases le_total q p with hqp | hqp
  · have l3 : Real.log q ≤ Real.log p := Real.log_le_log hq0 hqp
    rw [mul_div_assoc', div_le_div_iff₀ hp0 hq0] at h1
    nlinarith
  · have := Real.log_div_self_antitoneOn (show Real.exp 1 ≤ (p:ℝ) by linarith [Real.exp_one_lt_three])
      (show Real.exp 1 ≤ q by linarith [Real.exp_one_lt_three]) hqp
    have : 0 < Real.log p/p := by positivity
    simp only at *
    linarith

/-- Step count against contraction rate, in terms of `R = p/q` only. -/
lemma step_count {q p : ℝ} (hq : 3 ≤ q) (h : 100*q ≤ p) {b : ℝ} (hb : 0 < b) :
    b/2*√(p/q)/(1+Real.log (p/q)/2) ≤
      b*Real.log q/q*⌊√(p*q)/Real.log √(p*q)⌋₊ := by
  have hq0 : 0 < q := by linarith
  have hp0 : 0 < p := by linarith
  have l1 := one_le_log hq
  have hR : 1 ≤ p/q := by rw [le_div_iff₀ hq0]; linarith
  have hlR : 0 ≤ Real.log (p/q) := Real.log_nonneg hR
  have hs : √(p*q) = q*√(p/q) := by
    have : p*q = q^2*(p/q) := by field_simp
    rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq hq0.le]
  have hsR : 1 ≤ √(p/q) := Real.one_le_sqrt.mpr hR
  have hs1 : 1 < √(p*q) := by rw [hs]; nlinarith
  have hls : Real.log √(p*q) = Real.log q + Real.log (p/q)/2 := by
    rw [hs, Real.log_mul hq0.ne' (by positivity), Real.log_sqrt (by positivity)]
  have hf := floor_half (one_le_div_log hs1)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hf (by positivity))
  rw [hls, hs]
  have : b*Real.log q/q*(q*√(p/q)/(Real.log q+Real.log (p/q)/2)/2) =
      b/2*√(p/q)*Real.log q/(Real.log q+Real.log (p/q)/2) := by field_simp
  rw [this, div_le_div_iff₀ (by positivity) (by positivity)]
  have hk : 0 ≤ b/2*√(p/q) := by positivity
  nlinarith [mul_nonneg hk (mul_nonneg hlR (sub_nonneg.mpr l1))]

end CriticalFK.P83
