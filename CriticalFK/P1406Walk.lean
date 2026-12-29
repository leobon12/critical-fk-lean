import CriticalFK.P1431Sums
import CriticalFK.P33
import CriticalFK.P33Paper
import CriticalFK.P393
import CriticalFK.P1302Steps

/-! Endpoint tightness of the raw walk: the short-time bound of P33, read at the larger scale B·P. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1406
open I01

/-- The clock grows at least like B/2 when the scale is multiplied by B. -/
theorem peeling_scale {B P : ℝ} (hB : 1 ≤ B) (hP : 1 < P) (hBP : B ≤ P) :
    B / 2 * F05.peelingTime P ≤ F05.peelingTime (B * P) := by
  have hP0 : 0 < P := by linarith
  have h1 : 0 < Real.log P := Real.log_pos hP
  have h2 : 1 < B * P := by nlinarith
  have h3 : 0 < Real.log (B * P) := Real.log_pos h2
  have h4 : Real.log (B * P) ≤ 2 * Real.log P := by
    rw [Real.log_mul (by linarith) hP0.ne']
    have := Real.log_le_log (by linarith) hBP
    linarith
  unfold F05.peelingTime
  rw [show B / 2 * (Real.pi ^ 2 / 2 * P / Real.log P) =
    (Real.pi ^ 2 / 2 * (B * P)) / (2 * Real.log P) by field_simp]
  exact div_le_div_of_nonneg_left (by positivity) h3 h4

/-- Endpoints outside the box of size B·P. -/
def farEnds (x : ℝ) : Set (ℤ × ℤ) := {z | x < |(z.1 : ℝ)| ∨ x < |(z.2 : ℝ)|}

theorem walk_tail (A η : ℝ) (hη : 0 < η) : ∃ B P₀ : ℝ, 1 ≤ B ∧ ∀ P ≥ P₀, 1 < P →
    ∀ n : ℕ, (n : ℝ) ≤ A * F05.peelingTime P →
      S12.endpointLaw n (farEnds (B * P)) ≤ ENNReal.ofReal η := by
  obtain ⟨δ, P₁, hδ, H⟩ := P33.walk_short_oscillation (P393.logTail_of P73.E3_3_of) one_pos hη
  let B := max 1 (2 * A / δ)
  have hB : 1 ≤ B := le_max_left _ _
  refine ⟨B, max P₁ B, hB, fun P hP h1 n hn => ?_⟩
  have hP0 : 0 < P := by linarith
  have hBP : B ≤ P := (le_max_right _ _).trans hP
  have hP1 : P ≤ B * P := le_mul_of_one_le_left hP0.le hB
  have hT := P1298.peelingTime_pos h1
  have hT' := P1298.peelingTime_pos (h1.trans_le hP1)
  have hd : P33.duration (B * P) n ≤ δ := by
    unfold P33.duration
    rw [div_le_iff₀ hT']
    have h2 := peeling_scale hB h1 hBP
    have h3 : 2 * A ≤ B * δ := (div_le_iff₀ hδ).1 (le_max_right _ _)
    nlinarith
  have h4 := (H (B * P) (((le_max_left _ _).trans hP).trans hP1) (h1.trans_le hP1) n hd).le
  rw [S12.endpointLaw, Measure.map_apply Measurable.of_discrete (Set.to_countable _).measurableSet]
  refine le_trans (measure_mono ?_) h4
  intro w hw
  refine ⟨n, le_rfl, ?_⟩
  rw [one_mul, P33.wordVector_end, Prod.norm_def, lt_max_iff]
  exact hw

/-- Large counts are rare. -/
theorem count_tail (T x : ℝ) (hT : 1 < T) (hx : 0 < x) :
    ∑' n : ℕ, (if x < (n : ℝ) then S13.positiveCountMass T n else 0) ≤
      ENNReal.ofReal (4 * Real.exp 5 * T / x) * ∑' n : ℕ, S13.positiveCountMass T n := by
  have h1 : ENNReal.ofReal (2 * x) *
      ∑' n : ℕ, (if x < (n : ℝ) then S13.positiveCountMass T n else 0) ≤
      ENNReal.ofReal (8 * Real.exp 5 * T) * ∑' n : ℕ, S13.positiveCountMass T n := by
    refine le_trans ?_ (P1298.count_mean T hT)
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun n => ?_
    split_ifs with h
    · rw [mul_comm]
      refine mul_le_mul_right ?_ _
      rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    · rw [mul_zero]; exact zero_le
  have h2 : 0 < 2 * x := by linarith
  rw [mul_comm, ← ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_pos.2 h2).ne')
    (.inl ENNReal.ofReal_ne_top)] at h1
  refine h1.trans (le_of_eq ?_)
  rw [ENNReal.mul_div_right_comm, ← ENNReal.ofReal_div_of_pos h2]
  congr 2; field_simp; ring

/-- Endpoint tail at the random duration of the reference. -/
theorem green_tail (η : ℝ) (hη : 0 < η) : ∃ B P₀ : ℝ, 1 ≤ B ∧ ∀ P ≥ P₀, 1 < P →
    ∑' n : ℕ, S13.positiveCountMass (F05.peelingTime P) n * S12.endpointLaw n (farEnds (B * P)) ≤
      ENNReal.ofReal η * ∑' n : ℕ, S13.positiveCountMass (F05.peelingTime P) n := by
  let A := 8 * Real.exp 5 / η
  have hA : 0 < A := by positivity
  obtain ⟨B, P₀, hB, H⟩ := walk_tail A (η / 2) (by positivity)
  refine ⟨B, P₀, hB, fun P hP h1 => ?_⟩
  set T := F05.peelingTime P
  have hT : 1 < T := P1431.one_lt_peeling h1
  have h2 := count_tail T (A * T) hT (by positivity)
  have e : 4 * Real.exp 5 * T / (A * T) = η / 2 := by simp only [A]; field_simp; ring
  rw [e] at h2
  calc _ ≤ ∑' n : ℕ, (ENNReal.ofReal (η / 2) * S13.positiveCountMass T n +
        if A * T < (n : ℝ) then S13.positiveCountMass T n else 0) := by
        refine ENNReal.tsum_le_tsum fun n => ?_
        split_ifs with h
        · refine le_trans ?_ le_add_self
          have := P1302.endpoint_probability n
          exact mul_le_of_le_one_right zero_le prob_le_one
        · rw [add_zero, mul_comm]
          exact mul_le_mul_left (H P hP h1 n (not_lt.1 h)) _
    _ ≤ _ := by
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_left]
        refine (add_le_add le_rfl h2).trans (le_of_eq ?_)
        rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

end CriticalFK.P1406
