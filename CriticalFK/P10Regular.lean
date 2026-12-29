import CriticalFK.P10RoundWeights
import IGBlueprint.Lib.N25_2FieldBasics

noncomputable section
open MeasureTheory Set Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P10
open ST2

theorem bounded_round_regular (r : ℂ → ℝ) (hr : Continuous r)
    (hb : ∃ C : ℝ, ∀ z, |r z| ≤ C) :
    ∃ H : HMinusOne, ∀ φ : PlaneTest, H (hOneTest φ) = ∫ z, ground z * r z * φ z := by
  obtain ⟨C, hC⟩ := hb
  have hCp : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  let F : ℂ → EuclideanSpace ℝ (Fin 3) := fun z =>
    WithLp.toLp 2 ![Real.sqrt (ground z) * r z, 0, 0]
  have hcont : Continuous F := by
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    fin_cases i
    · exact (Real.continuous_sqrt.comp ground_continuous).mul hr
    · exact continuous_const
    · exact continuous_const
  have hsq (z : ℂ) : ‖F z‖ ^ 2 = ground z * r z ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [F, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
      Matrix.cons_val_succ, zero_pow (by decide : 2 ≠ 0), add_zero, mul_pow,
      Real.sq_sqrt (ground_pos z).le]
  have hmem : MemLp F 2 volume := by
    apply (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mpr
    apply (integrable_ground.const_mul (C ^ 2)).mono'
      (hcont.norm.pow 2).aestronglyMeasurable
    filter_upwards [] with z
    change |‖F z‖ ^ 2| ≤ C ^ 2 * ground z
    rw [abs_of_nonneg (sq_nonneg _), hsq]
    have hs : r z ^ 2 ≤ C ^ 2 := by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hCp).mpr (hC z)
    nlinarith [mul_le_mul_of_nonneg_left hs (ground_pos z).le]
  let H : HMinusOne := (innerSL ℝ (hmem.toLp F)).comp hOneSubmodule.subtypeL
  refine ⟨H, fun φ => ?_⟩
  change inner ℝ (hmem.toLp F) (jetLp φ) = _
  rw [L2.inner_def, jetLp, dite_eq_left (roundJet_memLp φ)]
  apply integral_congr_ae
  filter_upwards [hmem.coeFn_toLp, (roundJet_memLp φ).coeFn_toLp] with z h1 h2
  rw [h1, h2]
  change (∑ i : Fin 3, inner ℝ (F z i) (roundJet φ z i)) = _
  simp only [F, roundJet, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ, RCLike.inner_apply, zero_mul, add_zero]
  have hs := Real.sq_sqrt (ground_pos z).le
  simp only [conj_trivial]
  linear_combination r z * φ z * hs

theorem scalarPlane_add (H K : HMinusOne) : scalarPlane (H + K) = scalarPlane H + scalarPlane K := by
  ext φ
  rw [scalarPlane_spec (H + K) φ]
  change H _ + K _ = scalarPlane H φ + scalarPlane K φ
  rw [scalarPlane_spec H φ, scalarPlane_spec K φ]

theorem regular_scalar (r : ℂ → ℝ) (hr : Continuous r)
    (hb : ∃ C : ℝ, ∀ z, |r z| ≤ C) :
    ∃ H : HMinusOne, scalarPlane H = regular ⊤ r := by
  obtain ⟨H, hH⟩ := bounded_round_regular r hr hb
  refine ⟨H, ?_⟩
  ext φ
  rw [scalarPlane_spec H φ, hH,
    IGBlueprint.Lib.N25_2.regular_apply (hr.locallyIntegrable.locallyIntegrableOn _)]
  apply integral_congr_ae
  filter_upwards [] with z
  rw [dividedTest_apply]
  field_simp [ne_of_gt (ground_pos z)]

end CriticalFK.P10
