import CriticalFK.P348Circle
import CriticalFK.P348Gauss
import CriticalFK.P348Geo

/-! P348: the circle averages at one place, directly from their Gaussian law: at a deep level none is low, at an early level none is high. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P348
open MoT.S03S2 IGBlueprint.Lib.N76_1CirclePatch

variable {Rb Ro : ℝ} {M : ℕ}

theorem log_rr (M j : ℕ) : Real.log (rr M j) = -(Real.log M * j) := by
  unfold rr; rw [Real.log_inv, Real.log_pow]; ring

theorem dom_code (hRo : 0 < Ro) (hM : 2 ≤ M) {x : ℂ} (hx : ‖x‖ + Ro < Rb) (j : ℕ) : (x, rr M j * Ro) ∈ circleDomain (Dk Rb) := by
  have h0 := rr_pos hM j
  have h2 : rr M j ≤ 1 := by rw [← rr_zero M]; exact rr_anti hM (Nat.zero_le j)
  refine ⟨mul_pos h0 hRo, fun y hy => mem_Dk.2 ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm] at hy
  have h3 : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by simpa using norm_add_le (y - x) x
  have : rr M j * Ro ≤ Ro := by nlinarith
  simp only at hy
  linarith

/-- The law and the size of the variance. -/
theorem law_code (hRo : 0 < Ro) (hM : 2 ≤ M) {x : ℂ} (hx : ‖x‖ + Ro < Rb) (j : ℕ) : ∃ v : ℝ≥0,
    (S01.diskLaw 0 Rb).map (fun h => quantumCircle h x (rr M j * Ro)) = gaussianReal 0 v ∧
      (v : ℝ) ≤ Real.log M * j + (Real.log Rb - Real.log Ro) := by
  have h0 := rr_pos hM j
  have hRb : 0 < Rb := by linarith [norm_nonneg x]
  have h1 := circle_law hRb (dom_code hRo hM hx j)
  refine ⟨_, h1.2, ?_⟩
  rw [Real.coe_toNNReal _ h1.1]
  refine (cV_le hRb (by linarith)).trans (le_of_eq ?_)
  rw [Real.log_mul h0.ne' hRo.ne', log_rr]; ring

/-- **No code of a deep level is low.** -/
theorem low_one (hRo : 0 < Ro) (hM : 2 ≤ M) {x : ℂ} (hx : ‖x‖ + Ro < Rb) {J : ℕ} {b C1 : ℝ} (hb0 : 0 ≤ b)
    (hC1 : Real.log Rb - Real.log Ro ≤ C1) (hC0 : 0 ≤ C1) (hC2 : C1 ≤ Real.log M * J) (hb : b ≤ Real.log M * J) (hJ : 0 < J) :
    S01.diskLaw 0 Rb {h | -(quantumCircle h x (rr M J * Ro) + 2 * Real.log (rr M J)) < b} ≤
      ENNReal.ofReal (√2 / √(Real.log M * J) * Real.exp (-(2 * (Real.log M * J)) + 2 * b + 2 * C1)) := by
  obtain ⟨v, hv, hvS⟩ := law_code hRo hM hx J
  have hT : 0 < Real.log M := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
  set s : ℝ := Real.log M * J with hs
  have hs0 : 0 < s := by have : (0 : ℝ) < J := by exact_mod_cast hJ
                         positivity
  have mq : Measurable fun h : Fld (Dk Rb) => quantumCircle h x (rr M J * Ro) := P40.measurable_circle _ _ _
  have e1 : {h : Fld (Dk Rb) | -(quantumCircle h x (rr M J * Ro) + 2 * Real.log (rr M J)) < b} =
      (fun h => quantumCircle h x (rr M J * Ro)) ⁻¹' {y | 2 * s - b < y} := by
    ext h; simp only [mem_setOf_eq, mem_preimage, log_rr, ← hs]; constructor <;> intro h <;> linarith
  have hSpos : 0 < s + C1 := by linarith
  have hL : 0 < 2 * s - b := by linarith
  have hms : MeasurableSet {y : ℝ | 2 * s - b < y} := measurableSet_Ioi
  rw [e1, ← Measure.map_apply mq hms, hv]
  refine (gauss_tail (S := s + C1) (by linarith) hL).trans (ENNReal.ofReal_le_ofReal ?_)
  refine mul_le_mul ?_ (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
  · have h1 : √(s + C1) ≤ √2 * √s := by rw [← Real.sqrt_mul (by norm_num)]; exact Real.sqrt_le_sqrt (by linarith)
    rw [div_le_div_iff₀ hL (Real.sqrt_pos.2 hs0)]
    calc √(s + C1) * √s ≤ √2 * √s * √s := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
      _ = √2 * s := by rw [mul_assoc, Real.mul_self_sqrt hs0.le]
      _ ≤ √2 * (2 * s - b) := mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
  · have h2 : (2 * s - b) ^ 2 / (2 * (s + C1)) ≥ 2 * s - 2 * b - 2 * C1 := by
      rw [ge_iff_le, le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg b, mul_nonneg hb0 hC0]
    linarith

/-- **No code of an early level is high.** -/
theorem high_one (hRo : 0 < Ro) (hM : 2 ≤ M) {x : ℂ} (hx : ‖x‖ + Ro < Rb) (j : ℕ) {y C1 : ℝ}
    (hC1 : Real.log Rb - Real.log Ro ≤ C1) :
    S01.diskLaw 0 Rb {h | y ≤ -(quantumCircle h x (rr M j * Ro) + 2 * Real.log (rr M j))} ≤
      ENNReal.ofReal (Real.exp (C1 / 2 + 5 / 2 * (Real.log M * j) - y)) := by
  obtain ⟨v, hv, hvS⟩ := law_code hRo hM hx j
  have mq : Measurable fun h : Fld (Dk Rb) => quantumCircle h x (rr M j * Ro) := P40.measurable_circle _ _ _
  have e1 : {h : Fld (Dk Rb) | y ≤ -(quantumCircle h x (rr M j * Ro) + 2 * Real.log (rr M j))} =
      (fun h => quantumCircle h x (rr M j * Ro)) ⁻¹' {t | y - 2 * (Real.log M * j) ≤ -t} := by
    ext h; simp only [mem_setOf_eq, mem_preimage, log_rr]; constructor <;> intro h <;> linarith
  have hms : MeasurableSet {t : ℝ | y - 2 * (Real.log M * j) ≤ -t} := measurable_neg measurableSet_Ici
  rw [e1, ← Measure.map_apply mq hms, hv]
  refine (gauss_low _ _).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
  linarith

end CriticalFK.P348
