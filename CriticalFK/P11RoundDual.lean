import CriticalFK.ST2Sobolev
import CriticalFK.P11SobolevEnergy
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.Extend

noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Real ContDiff

namespace CriticalFK.P11
open ST2

theorem scalar_exists_of_bound (h : PlaneField)
    (hb : ∃ C : ℝ, ∀ φ : PlaneTest,
      ‖h φ‖ ≤ C * ‖hOneTest (dividedTest φ)‖) :
    ∃ H : HMinusOne, scalarPlane H = h := by
  let e := (P10.hOneTestCLM.comp P10.dividedTestCLM).toLinearMap
  have he (φ : PlaneTest) : e φ = hOneTest (dividedTest φ) := by
    change P10.hOneTestCLM (P10.dividedTestCLM φ) = _
    rw [P10.hOneTestCLM_apply, P10.dividedTestCLM_apply]
  have hb' : ∃ C : ℝ, ∀ φ : PlaneTest, ‖h φ‖ ≤ C * ‖e φ‖ := by
    simpa only [he] using hb
  obtain ⟨H, hH, -⟩ := exists_extension_norm_eq (LinearMap.range e)
    (h.toLinearMap.compLeftInverse e)
  refine ⟨H, ?_⟩
  ext φ
  rw [scalarPlane_spec H φ]
  rw [← he φ]
  rw [hH ⟨e φ, LinearMap.mem_range_self e φ⟩]
  exact LinearMap.compLeftInverse_apply_of_bdd h.toLinearMap e hb' φ (e φ) rfl

theorem compact_mul_energy (χ : PlaneTest) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : PlaneTest,
      planeEnergy (P10.mulTestCLM χ χ.contDiff φ) ≤ C * ‖hOneTest φ‖ ^ 2 := by
  let a : ℂ → ℝ := fun z => χ z ^ 2 +
    (χ z ^ 2 + (fderiv ℝ (fun w => χ w) z 1) ^ 2 +
      (fderiv ℝ (fun w => χ w) z Complex.I) ^ 2) / ground z
  have hac : Continuous a := by
    apply Continuous.add (χ.continuous.pow 2)
    apply Continuous.div
    · exact ((χ.continuous.pow 2).add
        ((χ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const |>.pow 2)).add
        ((χ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const |>.pow 2)
    · exact P10.ground_continuous
    · exact fun z => (P10.ground_pos z).ne'
  have has : HasCompactSupport a := by
    apply HasCompactSupport.add (χ.hasCompactSupport.comp_left (g := fun x : ℝ => x ^ 2) (by norm_num))
    change HasCompactSupport (fun z => _ / ground z)
    simp only [div_eq_mul_inv]
    apply HasCompactSupport.mul_right
    exact ((χ.hasCompactSupport.comp_left (g := fun x : ℝ => x ^ 2) (by norm_num)).add
      ((χ.hasCompactSupport.fderiv_apply (𝕜 := ℝ) 1).comp_left (g := fun x : ℝ => x ^ 2) (by norm_num))).add
      ((χ.hasCompactSupport.fderiv_apply (𝕜 := ℝ) Complex.I).comp_left (g := fun x : ℝ => x ^ 2) (by norm_num))
  obtain ⟨B₀, hB⟩ := hac.bddAbove_range_of_hasCompactSupport has
  let B := max B₀ 0
  have hB0 : 0 ≤ B := le_max_right _ _
  have hb (z : ℂ) : a z ≤ B := (hB (mem_range_self z)).trans (le_max_left _ _)
  refine ⟨5 * B, by positivity, fun φ => ?_⟩
  rw [hOneTest_norm]
  have hφd := φ.contDiff.differentiable (by simp)
  have hχd := χ.contDiff.differentiable (by simp)
  have hd (z v : ℂ) :
      fderiv ℝ (fun w => P10.mulTestCLM χ χ.contDiff φ w) z v =
        φ z * fderiv ℝ (fun w => χ w) z v + χ z * fderiv ℝ (fun w => φ w) z v := by
    change fderiv ℝ ((φ : ℂ → ℝ) * (χ : ℂ → ℝ)) z v = _
    rw [fderiv_mul (hφd z) (hχd z)]
    simp
  have hi : Integrable (fun z : ℂ => ground z * φ z ^ 2 +
      (fderiv ℝ (fun w => φ w) z 1) ^ 2 +
      (fderiv ℝ (fun w => φ w) z Complex.I) ^ 2) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact ((P10.ground_continuous.mul (φ.continuous.pow 2)).add
        ((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const |>.pow 2)).add
        ((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const |>.pow 2)
    · exact ((φ.hasCompactSupport.comp_left (g := fun x : ℝ => x ^ 2) (by norm_num)).mul_left.add
        ((φ.hasCompactSupport.fderiv_apply (𝕜 := ℝ) 1).comp_left (g := fun x : ℝ => x ^ 2) (by norm_num))).add
        ((φ.hasCompactSupport.fderiv_apply (𝕜 := ℝ) Complex.I).comp_left (g := fun x : ℝ => x ^ 2) (by norm_num))
  rw [← integral_const_mul]
  apply integral_mono_of_nonneg (Eventually.of_forall fun z => by positivity)
    (hi.const_mul (5 * B))
  apply Eventually.of_forall
  intro z
  dsimp only
  rw [hd, hd]
  simp only [P10.mulTestCLM_apply]
  have hg := P10.ground_pos z
  have hsum : 0 ≤ χ z ^ 2 + (fderiv ℝ (fun w => χ w) z 1) ^ 2 +
      (fderiv ℝ (fun w => χ w) z Complex.I) ^ 2 := by positivity
  have hdiv := div_nonneg hsum hg.le
  have h1 : χ z ^ 2 ≤ B := by have := hb z; dsimp [a] at this; linarith
  have h2 : χ z ^ 2 + (fderiv ℝ (fun w => χ w) z 1) ^ 2 +
      (fderiv ℝ (fun w => χ w) z Complex.I) ^ 2 ≤ B * ground z := by
    apply (div_le_iff₀ hg).1
    have := hb z
    dsimp [a] at this
    nlinarith [sq_nonneg (χ z)]
  have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg (φ z))
  have h4 := mul_le_mul_of_nonneg_right h1
    (show 0 ≤ (fderiv ℝ (fun w => φ w) z 1) ^ 2 +
      (fderiv ℝ (fun w => φ w) z Complex.I) ^ 2 by positivity)
  nlinarith [sq_nonneg (φ z * fderiv ℝ (fun w => χ w) z 1 -
      χ z * fderiv ℝ (fun w => φ w) z 1),
    sq_nonneg (φ z * fderiv ℝ (fun w => χ w) z Complex.I -
      χ z * fderiv ℝ (fun w => φ w) z Complex.I),
    mul_nonneg hB0 hg.le, mul_nonneg (mul_nonneg hB0 hg.le) (sq_nonneg (φ z)),
    mul_nonneg hB0 (sq_nonneg (fderiv ℝ (fun w => φ w) z 1)),
    mul_nonneg hB0 (sq_nonneg (fderiv ℝ (fun w => φ w) z Complex.I)),
    mul_nonneg (sq_nonneg (χ z)) (sq_nonneg (φ z))]

def cutoffField (χ : PlaneTest) (h : PlaneField) : PlaneField :=
  UniformConvergenceCLM.ofFun (RingHom.id ℝ) ℝ _ (h.comp (P10.mulTestCLM χ χ.contDiff))

theorem compact_scalar {h : PlaneField} (hh : NegSobolev (1 / 8) h) (χ : PlaneTest) :
    ∃ H : HMinusOne, scalarPlane H = cutoffField χ h := by
  apply scalar_exists_of_bound
  obtain ⟨C, hC, hc⟩ := hh (tsupport χ) (subset_univ _) χ.hasCompactSupport
  let ψ : PlaneTest := P10.mulTestCLM ground P10.ground_smooth χ
  obtain ⟨B, hB, hb⟩ := compact_mul_energy ψ
  let D : ℝ := (2 * π) ^ 2 * (4 * π ^ 2) ^ (1 / 8 : ℝ)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hM : 0 ≤ C * D * B := mul_nonneg (mul_nonneg hC.le hD) hB
  refine ⟨Real.sqrt (C * D * B), fun φ => ?_⟩
  let t := P10.mulTestCLM χ χ.contDiff φ
  have ht : tsupport t ⊆ tsupport χ := tsupport_mul_subset_right
  have ht' : t = P10.mulTestCLM ψ ψ.contDiff (dividedTest φ) := by
    ext z
    simp only [t, ψ, P10.mulTestCLM_apply, dividedTest_apply]
    field_simp [(P10.ground_pos z).ne']
  have h1 := hc t ht
  have h2 := sobolev_energy_bound t (by norm_num : (0 : ℝ) ≤ 1 / 8)
    (by norm_num : (1 / 8 : ℝ) ≤ 1)
  have h3 : planeEnergy t ≤ B * ‖hOneTest (dividedTest φ)‖ ^ 2 := by
    rw [ht']
    exact hb _
  have h4 : (h t) ^ 2 ≤ C * D * B * ‖hOneTest (dividedTest φ)‖ ^ 2 := by
    calc
      _ ≤ C * IGBlueprint.sobolevSq (1 / 8) t := h1
      _ ≤ C * (D * planeEnergy t) := mul_le_mul_of_nonneg_left h2 hC.le
      _ ≤ C * (D * (B * ‖hOneTest (dividedTest φ)‖ ^ 2)) := by gcongr
      _ = _ := by ring
  change ‖h t‖ ≤ _
  rw [Real.norm_eq_abs]
  have hs := Real.sq_sqrt hM
  have hn := norm_nonneg (hOneTest (dividedTest φ))
  have hr := Real.sqrt_nonneg (C * D * B)
  have hn' := mul_nonneg hr hn
  nlinarith [sq_abs (h t)]

end CriticalFK.P11
