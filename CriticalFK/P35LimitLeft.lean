import CriticalFK.P35Drift
import MoT.S13WA
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-! P35: the maximum side of the window identity when the drift tends to zero. The time integral is dominated since a
three-dimensional Brownian motion with drift is in a ball of radius `r` at time `t` with probability at most `C t^{-3/2}`. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P35
open MoT MoT.S04L1 MoT.S04B2 MoT.S24N8A MoT.Pf.S24_N7

/-- One coordinate is in an interval of length `2r` with probability at most `r/√t`. -/
theorem coord_small {r : ℝ} (hr : 0 ≤ r) (c : ℝ) {t : ℝ≥0} (ht : 0 < t) :
    MoT.wiener {w | |√2 * w t + c| ≤ r} ≤ ENNReal.ofReal (r / √t) := by
  have hm : Measurable fun w : HalfPath => w t := measurable_eval t
  have hI : MeasurableSet {z : ℝ | |√2 * z + c| ≤ r} := measurableSet_le (by fun_prop) measurable_const
  have e1 : MoT.wiener {w | |√2 * w t + c| ≤ r} = gaussianReal 0 t {z | |√2 * z + c| ≤ r} := by
    rw [← map_eval, ← wiener_eq, Measure.map_apply hm hI]; rfl
  have h2 : (0 : ℝ) < √2 := by positivity
  have hsub : {z : ℝ | |√2 * z + c| ≤ r} ⊆ Icc ((-r - c) / √2) ((r - c) / √2) := fun z hz => by
    have h := abs_le.1 (show |√2 * z + c| ≤ r from hz)
    exact ⟨by rw [div_le_iff₀ h2]; linarith [h.1], by rw [le_div_iff₀ h2]; linarith [h.2]⟩
  have hd : ∀ z, gaussianPDF 0 t z ≤ ENNReal.ofReal (√(2 * Real.pi * t))⁻¹ := fun z => by
    refine ENNReal.ofReal_le_ofReal ?_
    rw [gaussianPDFReal]
    refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity)
  have hts : 0 < √(t : ℝ) := Real.sqrt_pos.2 ht
  rw [e1, gaussianReal_of_var_ne_zero _ ht.ne']
  calc _ ≤ (volume.withDensity (gaussianPDF 0 t)) (Icc ((-r - c) / √2) ((r - c) / √2)) := measure_mono hsub
    _ = ∫⁻ z in Icc ((-r - c) / √2) ((r - c) / √2), gaussianPDF 0 t z := withDensity_apply _ measurableSet_Icc
    _ ≤ ∫⁻ _ in Icc ((-r - c) / √2) ((r - c) / √2), ENNReal.ofReal (√(2 * Real.pi * t))⁻¹ := lintegral_mono hd
    _ = ENNReal.ofReal ((√(2 * Real.pi * t))⁻¹ * (2 * r / √2)) := by
        rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2; ring
    _ ≤ ENNReal.ofReal (r / √t) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h3 : √(2 * Real.pi * t) = √(2 * Real.pi) * √t := Real.sqrt_mul (by positivity) _
        have h4 : 2 ≤ √(2 * Real.pi) := Real.le_sqrt_of_sq_le (by nlinarith [Real.pi_gt_three])
        have h5 : 1 ≤ √2 := Real.one_le_sqrt.2 one_le_two
        have h6 : 2 ≤ √(2 * Real.pi) * √2 := by nlinarith
        rw [h3, inv_mul_eq_div, div_div, div_le_div_iff₀ (by positivity) hts]
        have h7 : 0 ≤ r * √(t : ℝ) := by positivity
        nlinarith [mul_le_mul_of_nonneg_left h6 h7]

/-- The radial process with drift is at most `r` at time `t` with probability at most `(r/√t)³`. -/
theorem cp_small (a : ℝ) {r : ℝ} (hr : 0 ≤ r) {t : ℝ≥0} (ht : 0 < t) :
    (Measure.pi fun _ : Fin 3 => MoT.wiener) {b | cp 2 a b t ≤ r} ≤ ENNReal.ofReal (r / √t) ^ 3 := by
  let c : Fin 3 → ℝ := fun i => if i = 0 then a * t else 0
  have hsub : {b : Fin 3 → HalfPath | cp 2 a b t ≤ r} ⊆ Set.pi univ fun i => {w : HalfPath | |√2 * w t + c i| ≤ r} := by
    intro b hb
    have h : √((√2 * b 0 t + a * t) ^ 2 + 2 * b 1 t ^ 2 + 2 * b 2 t ^ 2) ≤ r := hb
    have hsq := (Real.sqrt_le_left hr).1 h
    have h2 (x : ℝ) : (√2 * x) ^ 2 = 2 * x ^ 2 := by rw [mul_pow, Real.sq_sqrt zero_le_two]
    intro i _
    change |√2 * b i t + c i| ≤ r
    refine abs_le_of_sq_le_sq ?_ hr
    fin_cases i
    · change (√2 * b 0 t + a * t) ^ 2 ≤ r ^ 2
      nlinarith [sq_nonneg (b 1 t), sq_nonneg (b 2 t)]
    · change (√2 * b 1 t + 0) ^ 2 ≤ r ^ 2
      rw [add_zero, h2]; nlinarith [sq_nonneg (√2 * b 0 t + a * t), sq_nonneg (b 2 t)]
    · change (√2 * b 2 t + 0) ^ 2 ≤ r ^ 2
      rw [add_zero, h2]; nlinarith [sq_nonneg (√2 * b 0 t + a * t), sq_nonneg (b 1 t)]
  refine (measure_mono hsub).trans ?_
  rw [Measure.pi_pi]
  refine (Finset.prod_le_pow_card _ _ _ fun i _ => coord_small hr (c i) ht).trans ?_
  simp

/-- The dominating function of time. -/
def timeBound (r : ℝ) (s : ℝ) : ℝ≥0∞ := ENNReal.ofReal ((1 + r) ^ 3 * 4 * (1 + ‖s‖) ^ (-(3 / 2) : ℝ))

theorem timeBound_spec {r s : ℝ} (hr : 0 ≤ r) (hs : s ≠ 0) :
    min 1 (ENNReal.ofReal (r / √|s|) ^ 3) ≤ timeBound r s := by
  have hs' : 0 < |s| := abs_pos.2 hs
  have hq : 0 < √|s| := Real.sqrt_pos.2 hs'
  have e1 : (1 + ‖s‖) ^ (-(3 / 2) : ℝ) = (√(1 + |s|) ^ 3)⁻¹ := by
    rw [Real.norm_eq_abs, Real.rpow_neg (by positivity), Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have h8 : √8 ≤ 4 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have key : ∀ x : ℝ, 0 < x → 1 + |s| ≤ 2 * x ^ 2 → √(1 + |s|) ^ 3 ≤ 4 * x ^ 3 := fun x hx h => by
    have h1 : √(1 + |s|) ≤ √2 * x := by
      rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt zero_le_two]; exact h
    have h2 : √2 ^ 3 ≤ 4 := by
      have : √2 ^ 3 = 2 * √2 := by rw [pow_succ, Real.sq_sqrt zero_le_two]
      rw [this]
      have : √2 ≤ 2 := by rw [Real.sqrt_le_left zero_le_two]; norm_num
      linarith
    calc √(1 + |s|) ^ 3 ≤ (√2 * x) ^ 3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 3
      _ = √2 ^ 3 * x ^ 3 := mul_pow _ _ _
      _ ≤ 4 * x ^ 3 := mul_le_mul_of_nonneg_right h2 (by positivity)
  have hp : 0 < √(1 + |s|) ^ 3 := by positivity
  unfold timeBound
  rw [e1]
  rcases le_total |s| 1 with h | h
  · refine (min_le_left _ _).trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← div_eq_mul_inv, one_le_div hp]
    have h1 := key 1 one_pos (by linarith)
    have h2 : (1 : ℝ) ≤ (1 + r) ^ 3 := one_le_pow₀ (by linarith)
    nlinarith
  · refine (min_le_right _ _).trans ?_
    rw [← ENNReal.ofReal_pow (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := key √|s| hq (by rw [Real.sq_sqrt hs'.le]; linarith)
    have h2 : r ^ 3 ≤ (1 + r) ^ 3 := pow_le_pow_left₀ hr (by linarith) 3
    rw [div_pow, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hp]
    calc r ^ 3 * √(1 + |s|) ^ 3 ≤ (1 + r) ^ 3 * (4 * √|s| ^ 3) := mul_le_mul h2 h1 hp.le (by positivity)
      _ = _ := by ring

theorem timeBound_int (r : ℝ) (hr : 0 ≤ r) : ∫⁻ s, timeBound r s < ∞ := by
  have h : Integrable (fun s : ℝ => (1 + r) ^ 3 * 4 * (1 + ‖s‖) ^ (-(3 / 2) : ℝ)) :=
    (integrable_one_add_norm (by simp; norm_num)).const_mul _
  exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun s => by positivity)).1 h.2

theorem measurable_timeBound (r : ℝ) : Measurable (timeBound r) := by unfold timeBound; fun_prop

end CriticalFK.P35
