import CriticalFK.S20DefsScales
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! P398: the deterministic estimates behind U10.3.scales (p.180), one parameter
at a time, for any time unit `T` comparable to `p / log p`. -/
noncomputable section
open Filter Set Real
open scoped Topology
namespace CriticalFK.P398

lemma pi_sq_bounds : 9 < π ^ 2 ∧ π ^ 2 < 10 := by
  have h1 := Real.pi_gt_three
  have h2 := Real.pi_lt_d2
  constructor <;> nlinarith

/-- The segment budget is comparable to `p / log p`. -/
lemma budget_bounds {p : ℕ} (hp : 6 ≤ log (p : ℝ)) :
    (p : ℝ) / log p ≤ (F14.segmentBudget p : ℝ) ∧
      (F14.segmentBudget p : ℝ) ≤ 6 * ((p : ℝ) / log p) := by
  obtain ⟨h9, h10⟩ := pi_sq_bounds
  have hl : 0 < log (p : ℝ) := by linarith
  have hp0 : (0 : ℝ) < p := by
    rcases Nat.eq_zero_or_pos p with h | h
    · subst h; simp at hp; linarith
    · exact_mod_cast h
  have h1 : 1 ≤ (p : ℝ) / log p := by
    rw [le_div_iff₀ hl]; linarith [Real.log_le_sub_one_of_pos hp0]
  have hu : F14.timeUnit p = π ^ 2 / 2 * ((p : ℝ) / log p) := by
    rw [F14.timeUnit]; ring
  have h4 : 4 * ((p : ℝ) / log p) ≤ F14.timeUnit p := by rw [hu]; nlinarith
  have h6 : F14.timeUnit p ≤ 6 * ((p : ℝ) / log p) := by rw [hu]; nlinarith
  rw [F14.segmentBudget, Nat.cast_max, Nat.cast_one]
  constructor
  · refine le_max_of_le_right ?_
    have := Nat.lt_floor_add_one (F14.timeUnit p)
    linarith
  · refine max_le (by linarith) ((Nat.floor_le (by linarith)).trans h6)

/-- All bounds at one parameter and one depth `y`. -/
lemma point {P δ b H T y : ℝ} {p k N : ℕ} (hP : 1 < P)
    (hband : S19.InPerimeterBand P k p) (hr : (k + N : ℝ) ≤ (1 - δ) * log P)
    (hδ : 0 < δ) (hb : b - 1 < δ / 8) (hl : 6 ≤ log (p : ℝ))
    (hlog : log (log P) + 1 + H ≤ 3 / 8 * δ * log P)
    (hT1 : (p : ℝ) / log p ≤ T) (hT2 : T ≤ 6 * ((p : ℝ) / log p))
    (hy0 : 0 ≤ y) (hy : y ≤ b * N + H) :
    0 < T ∧ δ / 2 * log P ≤ log (T * exp (-y)) ∧ log (T * exp (-y)) ≤ log p ∧
      log p ≤ log P - k ∧
      δ / 10 * p * exp (-y) ≤ 2 / π ^ 2 * (T * exp (-y)) * log (T * exp (-y)) ∧
      2 / π ^ 2 * (T * exp (-y)) * log (T * exp (-y)) ≤ 2 * p * exp (-y) := by
  obtain ⟨h9, h10⟩ := pi_sq_bounds
  obtain ⟨hp0, hlow, hup⟩ := hband
  have hp : (0 : ℝ) < p := by exact_mod_cast hp0
  have hP0 : 0 < P := by linarith
  have hL : 0 < log P := Real.log_pos hP
  have hl0 : 0 < log (p : ℝ) := by linarith
  have hq : 0 < (p : ℝ) / log p := div_pos hp hl0
  have hT : 0 < T := hq.trans_le hT1
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hlp1 : log P - (k + 1) ≤ log p := by
    have := Real.log_le_log (by positivity) hlow.le
    rwa [Real.log_mul hP0.ne' (exp_pos _).ne', Real.log_exp, ← sub_eq_add_neg] at this
  have hlp2 : log p ≤ log P - k := by
    have := Real.log_le_log hp hup
    rwa [Real.log_mul hP0.ne' (exp_pos _).ne', Real.log_exp, ← sub_eq_add_neg] at this
  have hlogr : log (T * exp (-y)) = log T - y := by
    rw [Real.log_mul hT.ne' (exp_pos _).ne', Real.log_exp, ← sub_eq_add_neg]
  have hll : log (log (p : ℝ)) ≤ log (log P) := Real.log_le_log hl0 (by linarith)
  have hlT1 : log p - log (log p) ≤ log T := by
    rw [← Real.log_div hp.ne' hl0.ne']; exact Real.log_le_log hq hT1
  have hlT2 : log T ≤ log p := by
    refine Real.log_le_log hT (hT2.trans ?_)
    rw [← mul_div_assoc, div_le_iff₀ hl0]; nlinarith
  have hNL : (N : ℝ) ≤ log P := by nlinarith
  have hbN : (b - 1) * N ≤ δ / 8 * log P :=
    mul_le_mul hb.le hNL hN (by positivity)
  have hr1 : δ / 2 * log P ≤ log (T * exp (-y)) := by rw [hlogr]; nlinarith
  have hr2 : log (T * exp (-y)) ≤ log p := by rw [hlogr]; linarith
  have hx0 : 0 < log (T * exp (-y)) := lt_of_lt_of_le (by positivity) hr1
  have hE := exp_pos (-y)
  have hc1 : 1 / 5 ≤ 2 / π ^ 2 := by rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  have hc2 : 2 / π ^ 2 ≤ 1 / 4 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hm1 : δ / 2 * p ≤ T * log (T * exp (-y)) := by
    calc δ / 2 * p = p / log p * (δ / 2 * log p) := by field_simp
      _ ≤ T * log (T * exp (-y)) :=
        mul_le_mul hT1 (le_trans (by nlinarith) hr1) (by positivity) hT.le
  have hm2 : T * log (T * exp (-y)) ≤ 6 * p := by
    calc T * log (T * exp (-y)) ≤ 6 * (p / log p) * log p :=
        mul_le_mul hT2 hr2 hx0.le (by positivity)
      _ = 6 * p := by field_simp
  have hm0 : 0 < T * log (T * exp (-y)) := mul_pos hT hx0
  have he : 2 / π ^ 2 * (T * exp (-y)) * log (T * exp (-y)) =
      2 / π ^ 2 * (T * log (T * exp (-y))) * exp (-y) := by ring
  refine ⟨hT, hr1, hr2, hlp2, ?_, ?_⟩
  · rw [he]
    refine mul_le_mul_of_nonneg_right ?_ hE.le
    calc δ / 10 * p = 1 / 5 * (δ / 2 * p) := by ring
      _ ≤ _ := mul_le_mul hc1 hm1 (by positivity) (by positivity)
  · rw [he]
    refine mul_le_mul_of_nonneg_right ?_ hE.le
    calc _ ≤ 1 / 4 * (6 * (p : ℝ)) := mul_le_mul hc2 hm2 hm0.le (by norm_num)
      _ ≤ 2 * p := by linarith

/-- Exact effect of a shift on `r ↦ (2/π²) r log r`. -/
lemma shift_ratio {r : ℝ} (hr : 0 < r) (hx : 0 < log r) (h : ℝ) :
    2 / π ^ 2 * (r * exp (-h)) * log (r * exp (-h)) / (2 / π ^ 2 * r * log r) - exp (-h) =
      -(exp (-h) * h) / log r := by
  have hpi := Real.pi_pos
  rw [Real.log_mul hr.ne' (exp_pos _).ne', Real.log_exp]
  field_simp
  ring

lemma shift_close (h : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ M : ℝ, 0 < M ∧ ∀ r : ℝ, 0 < r → M ≤ log r →
    |2 / π ^ 2 * (r * exp (-h)) * log (r * exp (-h)) / (2 / π ^ 2 * r * log r) - exp (-h)|
      < ε := by
  refine ⟨(|exp (-h) * h| + 1) / ε, by positivity, fun r hr hM => ?_⟩
  have hx : 0 < log r := lt_of_lt_of_le (by positivity) hM
  rw [shift_ratio hr hx, abs_div, abs_neg, abs_of_pos hx, div_lt_iff₀ hx]
  rw [div_le_iff₀ hε] at hM
  linarith

/-- `m_{P(r)} / r → 1` as `log r → ∞`. -/
lemma unit_close {ε : ℝ} (hε : 0 < ε) : ∃ M : ℝ, 0 < M ∧ ∀ r : ℝ, 0 < r → M ≤ log r →
    |π ^ 2 / 2 * (2 / π ^ 2 * r * log r) / log (2 / π ^ 2 * r * log r) / r - 1| < ε := by
  have hlim : Tendsto (fun x : ℝ => (1 + log x / x + log (2 / π ^ 2) / x)⁻¹) atTop (𝓝 1) := by
    have h1 : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    have h2 : Tendsto (fun x : ℝ => log (2 / π ^ 2) / x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add h1 |>.add h2).inv₀ (by norm_num)
  obtain ⟨M, hM⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hlim ε hε)
  refine ⟨max M 1, by positivity, fun r hr hx => ?_⟩
  have hx0 : 0 < log r := lt_of_lt_of_le (by positivity) hx
  have hpi := Real.pi_pos
  have h := hM (log r) ((le_max_left _ _).trans hx)
  rw [Real.dist_eq] at h
  convert h using 3
  rw [Real.log_mul (by positivity) hx0.ne', Real.log_mul (by positivity) hr.ne']
  have : 1 + log (log r) / log r + log (2 / π ^ 2) / log r =
      (log (2 / π ^ 2) + log r + log (log r)) / log r := by field_simp; ring
  rw [this, inv_div]
  field_simp

end CriticalFK.P398
