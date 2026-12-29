import CriticalFK.P162BinApproximation
import CriticalFK.P162LabelLimits

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P162
open S08

theorem logTail_stepApproximation {q : ℤ → ℝ} (hq : P33.LogTail q)
    {P : ℕ → ℝ} (hp : ∀ n, 1 < P n) (hP : Tendsto P atTop atTop) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      StepApproximation (qStepLaw q (P n)) (cauchyStepLaw (mesh (P n))) (mesh (P n) * ε) := by
  intro ε hε
  let K := 80 * Real.pi ^ 2 + 9
  have hK : 0 < K := by dsimp [K]; positivity
  have hK8 : (8 : ℝ) ≤ K := by dsimp [K]; nlinarith [sq_nonneg Real.pi]
  have hKA : 80 * Real.pi ^ 2 ≤ K := by dsimp [K]; linarith
  let a := ε / (16 * K)
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (16 * K / (ε * a))
  let R := a * (N + 1)
  have hR : 0 < R := by dsimp [R]; positivity
  have hs : K * a ≤ ε / 4 := by dsimp [a]; field_simp; nlinarith
  have ht : 2 * K / R ≤ ε / 4 := by
    have H := (div_lt_iff₀ (mul_pos hε ha)).mp hN
    rw [div_le_iff₀ hR]
    dsimp [R]
    nlinarith [mul_pos hε ha]
  have hl := (reference_label_limit hq hp hP ha N).eventually_le_const
    (show (0 : ℝ) < ε / 4 / (R + 1) by positivity)
  have hm (s : Bool) := (reference_trunc_mean_limit hq hR s).comp hP |>.eventually_le_const
    (show (0 : ℝ) < ε / 4 by positivity)
  filter_upwards [hP.eventually (reference_cap_bound hq ha),
    hP.eventually (reference_cap_bound hq hR), hl, hm true, hm false] with n hca hcR hlabel hm1 hm2
  let _ := hq.isProbabilityMeasure_move
  have hpμ : IsProbabilityMeasure (qStepLaw q (P n)) := by unfold qStepLaw; infer_instance
  let _ := hpμ
  have hhn : (0 : ℝ) < mesh (P n) := mesh_pos (hp n)
  have hcauchy (b : ℝ) (hb : 0 < b) (s : Bool) :
      (∫ x, cappedSquare b (coord s x) ∂cauchyStepLaw (mesh (P n))) / mesh (P n) ≤ K / b := by
    rw [div_le_iff₀ hhn]
    have H := cauchy_coord_cap (mesh_pos (hp n)) hb s
    calc
      _ ≤ 8 * (mesh (P n) : ℝ) / b := H
      _ ≤ K * (mesh (P n) : ℝ) / b := by gcongr
      _ = _ := by ring
  have H := stepApproximation_of_bins (qStepLaw q (P n)) (cauchyStepLaw (mesh (P n)))
    ha hhn hK (by positivity : 0 < ε / 4) N hs ht hlabel
    (fun s => (hca s).trans (div_le_div_of_nonneg_right hKA ha.le)) (hcauchy a ha)
    (fun s => (hcR s).trans (div_le_div_of_nonneg_right hKA hR.le)) (hcauchy R hR) ?_
  · convert H using 1 <;> ring
  intro s
  rw [cauchy_coord_truncated_mean (mesh_pos (hp n)), sub_zero]
  cases s; exact hm2; exact hm1

/-- Functional limit for every weight in the logarithmic Cauchy domain of attraction. -/
theorem logTail_functional_limit {q : ℤ → ℝ} (hq : P33.LogTail q)
    {P : ℕ → ℝ} (hp : ∀ n, 1 < P n) (hP : Tendsto P atTop atTop)
    {z : ℕ → ℝ × ℝ} {z₀ : ℝ × ℝ} (hz : Tendsto z atTop (𝓝 z₀)) :
    S03.WeakLimit
      (fun n => (Measure.infinitePi (fun _ : ℕ => qStepLaw q (P n))).map (sumPath (mesh (P n)) (z n)))
      (rawLimitLaw z₀) := by
  let _ := hq.isProbabilityMeasure_move
  exact cauchy_invariance_of_stepApproximation (fun n => by unfold qStepLaw; infer_instance)
    (fun n => mesh_pos (hp n)) (mesh_coe_tendsto hP) (logTail_stepApproximation hq hp hP) hz

end CriticalFK.P162
