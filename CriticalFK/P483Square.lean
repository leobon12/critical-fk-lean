import CriticalFK.P483Step

/-! P483: two functions of the peeling chain: one comparable with the square of the perimeter whose mean does
not increase (this gives the factor of `TailSmall`), one whose mean falls by one in each step (termination). -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal BigOperators Classical
namespace CriticalFK.P483
open F10 F14 S08 P161

/-- **A function comparable with the square of the perimeter which does not increase in the mean.** -/
theorem exists_square : ∃ (c C : ℝ) (W : SideLengths → ℝ≥0∞), 0 < c ∧ 0 < C ∧
    (∀ b, next b W ≤ W b) ∧ (∀ b, ENNReal.ofReal (c * (b.perimeter : ℝ) ^ 2) ≤ W b) ∧
    ∀ b, W b ≤ ENNReal.ofReal (C * (b.perimeter : ℝ) ^ 2) := by
  obtain ⟨C₁, C₂, hw⟩ := exists_weights
  obtain ⟨A, hA, hd⟩ := drift hw summable_f mass_half
  have hA0 : 0 ≤ A := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 := hw.c1
  have h2 := hw.c2
  refine ⟨1 / C₂, 4 * (1 + A / Real.log 2) / C₁, lift (logPlus A), by positivity, by positivity,
    fun b => ?_, fun b => ?_, fun b => ?_⟩
  · refine (next_lift_le (logPlus_nonneg hA0) b).trans ?_
    have hf := f_pos recursion b.perimeter
    have hp := logPlus_nonneg hA0 b.perimeter
    have h : ∀ a : Side, (∑' i, ENNReal.ofReal (term (logPlus A) b.perimeter (b.get a) i)) *
        ENNReal.ofReal (1 / S03.f b.perimeter) ≤
          ENNReal.ofReal (logPlus A b.perimeter / 2) * ENNReal.ofReal (1 / S03.f b.perimeter) := by
      intro a
      obtain ⟨hs, hle⟩ := hd _ _ (perimeter_two b) (get_le b a)
      rw [← ENNReal.ofReal_tsum_of_nonneg (term_nonneg hw (logPlus_nonneg hA0) _ _) hs]
      gcongr
    rw [tsum_side]
    refine (add_le_add (h _) (h _)).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity), lift]
    congr 1; ring
  all_goals
    have hp : (2 : ℝ) ≤ b.perimeter := by exact_mod_cast perimeter_two b
    have hf := f_pos recursion b.perimeter
    have hlp : 0 ≤ Real.log (b.perimeter : ℝ) := Real.log_nonneg (by linarith)
    have hlq : Real.log 2 ≤ Real.log ((b.perimeter : ℝ) + 2) := Real.log_le_log (by norm_num) (by linarith)
    refine ENNReal.ofReal_le_ofReal ?_
    unfold logPlus
  · have h3 : Real.log ((b.perimeter : ℝ) + 2) ≤ Real.log b.perimeter + A := by
      have h4 : Real.log ((b.perimeter : ℝ) + 2) ≤ Real.log (2 * b.perimeter) :=
        Real.log_le_log (by linarith) (by linarith)
      rw [Real.log_mul (by norm_num) (by linarith)] at h4
      have := Real.log_two_lt_d9
      linarith
    rw [le_div_iff₀ hf]
    have h5 : S03.f b.perimeter * (b.perimeter : ℝ) ^ 2 ≤ C₂ * Real.log ((b.perimeter : ℝ) + 2) := by
      calc S03.f b.perimeter * (b.perimeter : ℝ) ^ 2
          ≤ C₂ * Real.log ((b.perimeter : ℝ) + 2) / ((b.perimeter : ℝ) + 1) ^ 2 * ((b.perimeter : ℝ) + 1) ^ 2 := by
            gcongr
            · exact div_nonneg (mul_nonneg h2.le (hl2.le.trans hlq)) (by positivity)
            · exact hw.up _
            · linarith
        _ = _ := by field_simp
    calc 1 / C₂ * (b.perimeter : ℝ) ^ 2 * S03.f b.perimeter
        = 1 / C₂ * (S03.f b.perimeter * (b.perimeter : ℝ) ^ 2) := by ring
      _ ≤ 1 / C₂ * (C₂ * Real.log ((b.perimeter : ℝ) + 2)) := by gcongr
      _ = Real.log ((b.perimeter : ℝ) + 2) := by field_simp
      _ ≤ _ := h3
  · have hL : 0 < Real.log ((b.perimeter : ℝ) + 2) := hl2.trans_le hlq
    have h3 : Real.log b.perimeter + A ≤ (1 + A / Real.log 2) * Real.log ((b.perimeter : ℝ) + 2) := by
      have h4 : Real.log b.perimeter ≤ Real.log ((b.perimeter : ℝ) + 2) := Real.log_le_log (by linarith) (by linarith)
      have h5 : A ≤ A / Real.log 2 * Real.log ((b.perimeter : ℝ) + 2) := by
        calc A = A / Real.log 2 * Real.log 2 := by field_simp
          _ ≤ _ := by gcongr
      linarith
    rw [div_le_iff₀ hf]
    calc Real.log b.perimeter + A ≤ (1 + A / Real.log 2) * Real.log ((b.perimeter : ℝ) + 2) := h3
      _ = 1 / C₁ * (1 + A / Real.log 2) * ((b.perimeter : ℝ) + 1) ^ 2 *
          (C₁ * Real.log ((b.perimeter : ℝ) + 2) / ((b.perimeter : ℝ) + 1) ^ 2) := by field_simp
      _ ≤ 1 / C₁ * (1 + A / Real.log 2) * (2 * (b.perimeter : ℝ)) ^ 2 * S03.f b.perimeter := by
          gcongr
          · linarith
          · exact hw.low _
      _ = _ := by ring

/-- **A function whose mean falls by at least one in each step.** -/
theorem exists_clock : ∃ W : SideLengths → ℝ≥0∞, (∀ b, W b ≠ ⊤) ∧ ∀ b, 1 + next b W ≤ W b := by
  obtain ⟨C₁, C₂, hw⟩ := exists_weights
  obtain ⟨c, hc, hd⟩ := loss hw summable_f mass_half
  have h2 := hw.c2
  set K := C₂ / (2 * c) with hK
  have hK0 : 0 < K := by positivity
  refine ⟨fun b => ENNReal.ofReal K * lift (fun _ => 1) b, fun b =>
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top, fun b => ?_⟩
  have hf := f_pos recursion b.perimeter
  have hp : (2 : ℝ) ≤ b.perimeter := by exact_mod_cast perimeter_two b
  have hp0 : (0 : ℝ) < b.perimeter := by linarith
  have h : ∀ a : Side, (∑' i, ENNReal.ofReal (term (fun _ => 1) b.perimeter (b.get a) i)) *
      ENNReal.ofReal (1 / S03.f b.perimeter) ≤
        ENNReal.ofReal ((1 / 2 - c / b.perimeter) * (1 / S03.f b.perimeter)) := by
    intro a
    obtain ⟨hs, hle⟩ := hd _ _ (perimeter_two b) (get_le b a)
    rw [← ENNReal.ofReal_tsum_of_nonneg (term_nonneg hw (fun _ => zero_le_one) _ _) hs,
      ← ENNReal.ofReal_mul' (by positivity)]
    gcongr
  have hpos : 0 ≤ 1 / 2 - c / (b.perimeter : ℝ) := by
    obtain ⟨hs, hle⟩ := hd _ _ (perimeter_two b) (get_le b .left)
    exact (tsum_nonneg (term_nonneg hw (fun _ => zero_le_one) _ _)).trans hle
  have hn : next b (lift fun _ => 1) ≤ ENNReal.ofReal ((1 - 2 * c / b.perimeter) * (1 / S03.f b.perimeter)) := by
    refine (next_lift_le (fun _ => zero_le_one) b).trans ?_
    rw [tsum_side]
    refine (add_le_add (h _) (h _)).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  have hone : 1 ≤ K * (2 * c / b.perimeter * (1 / S03.f b.perimeter)) := by
    have h3 : S03.f b.perimeter * b.perimeter ≤ C₂ := by
      have h4 : Real.log ((b.perimeter : ℝ) + 2) ≤ b.perimeter + 1 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < b.perimeter + 2 by positivity); linarith
      calc S03.f b.perimeter * b.perimeter
          ≤ C₂ * Real.log ((b.perimeter : ℝ) + 2) / ((b.perimeter : ℝ) + 1) ^ 2 * (b.perimeter + 1) := by
            have := hw.up b.perimeter
            have h5 := hf.le.trans this
            gcongr; linarith
        _ ≤ C₂ * (b.perimeter + 1) / ((b.perimeter : ℝ) + 1) ^ 2 * (b.perimeter + 1) := by gcongr
        _ = C₂ := by field_simp
    have e : K * (2 * c / b.perimeter * (1 / S03.f b.perimeter)) = C₂ / (S03.f b.perimeter * b.perimeter) := by
      rw [hK]; field_simp
    rw [e]; exact (one_le_div (by positivity)).2 h3
  have h6 : 0 ≤ 1 - 2 * c / (b.perimeter : ℝ) := by
    have : 2 * c / (b.perimeter : ℝ) = 2 * (c / b.perimeter) := by ring
    rw [this]; linarith
  calc 1 + next b (fun b => ENNReal.ofReal K * lift (fun _ => 1) b)
      ≤ ENNReal.ofReal (K * (2 * c / b.perimeter * (1 / S03.f b.perimeter))) +
        ENNReal.ofReal K * ENNReal.ofReal ((1 - 2 * c / b.perimeter) * (1 / S03.f b.perimeter)) := by
        refine add_le_add ?_ ?_
        · rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hone
        · rw [next_mul]; gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_mul hK0.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        simp only [lift]
        rw [← ENNReal.ofReal_mul hK0.le]; congr 1; ring

end CriticalFK.P483
