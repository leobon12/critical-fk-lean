import CriticalFK.P11RoundDual
import CriticalFK.P10Energy

noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped Classical

namespace CriticalFK.P11
open ST2

def groundTest : PlaneTest →L[ℝ] PlaneTest :=
  P10.mulTestCLM ground P10.ground_smooth

theorem divided_groundTest (φ : PlaneTest) : dividedTest (groundTest φ) = φ := by
  ext z
  change dividedTest (P10.mulTestCLM ground P10.ground_smooth φ) z = φ z
  rw [dividedTest_apply, P10.mulTestCLM_apply, mul_div_cancel_right₀ _ (P10.ground_pos z).ne']

theorem groundTest_divided (φ : PlaneTest) : groundTest (dividedTest φ) = φ := by
  ext z
  change P10.mulTestCLM ground P10.ground_smooth (dividedTest φ) z = φ z
  rw [P10.mulTestCLM_apply, dividedTest_apply, div_mul_cancel₀ _ (P10.ground_pos z).ne']

theorem scalar_of_ground_bound (h : PlaneField)
    (hb : ∃ C : ℝ, ∀ φ : PlaneTest, ‖h (groundTest φ)‖ ≤ C * ‖hOneTest φ‖) :
    ∃ H : HMinusOne, scalarPlane H = h := by
  obtain ⟨C, hC⟩ := hb
  apply scalar_exists_of_bound
  exact ⟨C, fun φ => by simpa only [groundTest_divided] using hC (dividedTest φ)⟩

theorem compact_multiplier_norm (χ : PlaneTest) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : PlaneTest,
      ‖hOneTest (P10.mulTestCLM χ χ.contDiff φ)‖ ≤ C * ‖hOneTest φ‖ := by
  let a : ℂ → ℝ := fun z => χ z ^ 2 + ‖fderiv ℝ (fun w => χ w) z‖ ^ 2 / ground z
  have ha : Continuous a := (χ.continuous.pow 2).add
    (((χ.contDiff.continuous_fderiv (by simp)).norm.pow 2).div
      P10.ground_continuous (fun z => (P10.ground_pos z).ne'))
  have hac : HasCompactSupport a := by
    apply HasCompactSupport.add (χ.hasCompactSupport.comp_left (g := fun x : ℝ => x ^ 2) (by norm_num))
    simp only [div_eq_mul_inv]
    exact ((χ.hasCompactSupport.fderiv (𝕜 := ℝ)).norm.comp_left
      (g := fun x : ℝ => x ^ 2) (by norm_num)).mul_right
  obtain ⟨B₀, hB⟩ := ha.bddAbove_range_of_hasCompactSupport hac
  let B := max B₀ 0
  have hB0 : 0 ≤ B := le_max_right _ _
  have hb (z : ℂ) : a z ≤ B := (hB (mem_range_self z)).trans (le_max_left _ _)
  have h1 (z : ℂ) : χ z ^ 2 ≤ B := by
    have := hb z
    have hd : 0 ≤ ‖fderiv ℝ (fun w => χ w) z‖ ^ 2 / ground z :=
      div_nonneg (sq_nonneg _) (P10.ground_pos z).le
    dsimp [a] at this
    linarith
  have h2 (z : ℂ) : ‖fderiv ℝ (fun w => χ w) z‖ ^ 2 ≤ B * ground z := by
    apply (div_le_iff₀ (P10.ground_pos z)).1
    have := hb z
    dsimp [a] at this
    nlinarith [sq_nonneg (χ z)]
  refine ⟨Real.sqrt (5 * B), Real.sqrt_nonneg _, fun φ => ?_⟩
  have hm := P10.weighted_multiplier_energy χ χ.contDiff B B hB0 hB0 h1 h2 φ
  have hs : (Real.sqrt (5 * B)) ^ 2 = 5 * B := Real.sq_sqrt (by positivity)
  have hsn : 0 ≤ Real.sqrt (5 * B) * ‖hOneTest φ‖ := by positivity
  nlinarith [norm_nonneg (hOneTest (P10.mulTestCLM χ χ.contDiff φ))]

theorem local_round_bound {h : PlaneField} (hh : NegSobolev (1 / 8) h)
    {K : Set ℂ} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : PlaneTest, tsupport φ ⊆ K →
      ‖h (groundTest φ)‖ ≤ C * ‖hOneTest φ‖ := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : ℂ)
  let χ : ContDiffBump (0 : ℂ) := ⟨max R 1, max R 1 + 1, by positivity, by linarith⟩
  let t : PlaneTest := ⟨χ, χ.contDiff, χ.hasCompactSupport, subset_univ _⟩
  obtain ⟨H, hH⟩ := compact_scalar hh t
  refine ⟨‖H‖, norm_nonneg H, fun φ hφ => ?_⟩
  have he : cutoffField t h (groundTest φ) = h (groundTest φ) := by
    change h (P10.mulTestCLM t t.contDiff (groundTest φ)) = _
    congr 1
    ext z
    change (φ z * ground z) * χ z = φ z * ground z
    by_cases hz : z ∈ tsupport φ
    · have hz' : z ∈ Metric.closedBall 0 χ.rIn := by
        change dist z 0 ≤ max R 1
        exact (hR (hφ hz)).le.trans (le_max_left _ _)
      rw [χ.one_of_mem_closedBall hz']
      exact mul_one _
    · rw [image_eq_zero_of_notMem_tsupport hz, zero_mul, zero_mul]
  rw [← he, ← hH, scalarPlane_spec H (groundTest φ), divided_groundTest]
  exact H.le_opNorm _

end CriticalFK.P11
