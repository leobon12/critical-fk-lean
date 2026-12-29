import CriticalFK.P48HOneSmoothLinear
import CriticalFK.P10Regular

noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P48
open ST2 S01 P10

def sphereMassJet (g : Sphere → ℝ) (z : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.sqrt (ground z) * g (pt z), 0, 0]

theorem sphereMassJet_continuous {g : Sphere → ℝ} (hg : Continuous g) :
    Continuous (sphereMassJet g) := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact (Real.continuous_sqrt.comp ground_continuous).mul (hg.comp OnePoint.continuous_coe)
  · exact continuous_const
  · exact continuous_const

theorem sphereMassJet_norm_sq (g : Sphere → ℝ) (z : ℂ) :
    ‖sphereMassJet g z‖ ^ 2 = ground z * g (pt z) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [sphereMassJet, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
    Matrix.cons_val_succ, zero_pow (by decide : 2 ≠ 0), add_zero, mul_pow,
    Real.sq_sqrt (ground_pos z).le]

theorem sphereMassJet_memLp {g : Sphere → ℝ} (hg : Continuous g) :
    MemLp (sphereMassJet g) 2 volume := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg (g pole)).trans (hC pole (mem_univ _))
  apply (memLp_two_iff_integrable_sq_norm (sphereMassJet_continuous hg).aestronglyMeasurable).mpr
  apply (integrable_ground.const_mul (C ^ 2)).mono'
    ((sphereMassJet_continuous hg).norm.pow 2).aestronglyMeasurable
  filter_upwards [] with z
  change ‖‖sphereMassJet g z‖ ^ 2‖ ≤ C ^ 2 * ground z
  rw [Real.norm_of_nonneg (sq_nonneg _), sphereMassJet_norm_sq]
  have hs : g (pt z) ^ 2 ≤ C ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (sq_le_sq₀ (norm_nonneg _) hC0).mpr (hC (pt z) (mem_univ _))
  nlinarith [mul_le_mul_of_nonneg_left hs (ground_pos z).le]

def sphereMassLp (g : Sphere → ℝ) : JetSpace :=
  if h : MemLp (sphereMassJet g) 2 volume then h.toLp (sphereMassJet g) else 0

theorem sphereMassLp_coe {g : Sphere → ℝ} (hg : Continuous g) :
    (sphereMassLp g : ℂ → EuclideanSpace ℝ (Fin 3)) =ᵐ[volume] sphereMassJet g := by
  rw [sphereMassLp, dite_eq_left (sphereMassJet_memLp hg)]
  exact (sphereMassJet_memLp hg).coeFn_toLp

def sphereMassDual (g : Sphere → ℝ) : HMinusOne :=
  (innerSL ℝ (sphereMassLp g)).comp hOneSubmodule.subtypeL

theorem sphereMassDual_apply_test {g : Sphere → ℝ} (hg : Continuous g) (φ : PlaneTest) :
    sphereMassDual g (hOneTest φ) = ∫ z, ground z * g (pt z) * φ z := by
  change inner ℝ (sphereMassLp g) (jetLp φ) = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [sphereMassLp_coe hg, jetLp_coe φ] with z h1 h2
  rw [h1, h2]
  change (∑ i : Fin 3, inner ℝ (sphereMassJet g z i) (roundJet φ z i)) = _
  simp only [sphereMassJet, roundJet, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ, RCLike.inner_apply, zero_mul, add_zero,
    conj_trivial]
  linear_combination g (pt z) * φ z * Real.sq_sqrt (ground_pos z).le

theorem sphereMassDual_scalarPlane {g : Sphere → ℝ} (hg : Continuous g) :
    scalarPlane (sphereMassDual g) = regular ⊤ (fun z => g (pt z)) := by
  ext φ
  have hc : Continuous (fun z => g (pt z)) := hg.comp OnePoint.continuous_coe
  rw [scalarPlane_spec, sphereMassDual_apply_test hg,
    Lib.N25_2.regular_apply (hc.locallyIntegrable.locallyIntegrableOn _)]
  apply integral_congr_ae
  filter_upwards [] with z
  rw [dividedTest_apply]
  field_simp [ne_of_gt (ground_pos z)]

theorem sphereRegular_eq {g : Sphere → ℝ} (hg : Continuous g) :
    sphereRegular g = sphereMassDual g := by
  apply scalarPlane_injective
  rw [sphereMassDual_scalarPlane hg]
  have h := scalarize_spec 0 (regular ⊤ (fun z => g (pt z)))
    ⟨sphereMassDual g, by rw [localField_zero, sphereMassDual_scalarPlane hg]⟩
  simpa only [localField_zero, sphereRegular] using h

theorem sphereRegular_scalarPlane {g : Sphere → ℝ} (hg : Continuous g) :
    scalarPlane (sphereRegular g) = regular ⊤ (fun z => g (pt z)) := by
  rw [sphereRegular_eq hg, sphereMassDual_scalarPlane hg]

theorem sphereRegular_apply {g h : Sphere → ℝ} (hg : Continuous g) (hh : SmoothSphereFunction h) :
    sphereRegular g (sphereHOne h) = ∫ z, ground z * g (pt z) * h (pt z) := by
  rw [sphereRegular_eq hg]
  change inner ℝ (sphereMassLp g) (sphereHOne h : JetSpace) = _
  rw [sphereHOne_coe hh, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [sphereMassLp_coe hg, sphereFunctionJetLp_coe h hh] with z h1 h2
  rw [h1, h2]
  change (∑ i : Fin 3, inner ℝ (sphereMassJet g z i) (sphereFunctionJet h z i)) = _
  simp only [sphereMassJet, sphereFunctionJet, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ, RCLike.inner_apply, zero_mul, add_zero,
    conj_trivial]
  linear_combination g (pt z) * h (pt z) * Real.sq_sqrt (ground_pos z).le

end CriticalFK.P48
