import CriticalFK.F03EllipticAnalytic
import CriticalFK.F03SectorGeometry

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology

namespace CriticalFK.F03

lemma ellipticRadicand_sector_lower {ε : ℝ} (hε : 0 < ε) (hεπ : ε < π)
    {σ : ℂ} (hσ : σ ∈ slitSector ε) (hsmall : ‖σ‖ ≤ 1) (θ : ℝ) :
    sectorConstant ε * ‖σ‖ ≤ ‖ellipticRadicand σ θ‖ := by
  have hlow := sector_norm_affine_lower hε hεπ hσ (sq_nonneg (cos θ)) (sq_nonneg (sin θ))
  have hconv : ‖σ‖ ≤ cos θ ^ 2 * ‖σ‖ + sin θ ^ 2 := by
    have hsum := cos_sq_add_sin_sq θ
    nlinarith [mul_nonneg (sub_nonneg.mpr hsmall) (sq_nonneg (sin θ)),
      show ‖σ‖ * (cos θ ^ 2 + sin θ ^ 2) = ‖σ‖ by rw [hsum, mul_one]]
  calc
    _ ≤ sectorConstant ε * (cos θ ^ 2 * ‖σ‖ + sin θ ^ 2) :=
      mul_le_mul_of_nonneg_left hconv (sectorConstant_pos hε hεπ).le
    _ ≤ _ := by
      convert! hlow using 1
      unfold ellipticRadicand
      push_cast
      rw [mul_comm σ]

lemma ellipticInvRoot_sector_bound {ε : ℝ} (hε : 0 < ε) (hεπ : ε < π)
    {σ : ℂ} (hσ : σ ∈ slitSector ε) (hsmall : ‖σ‖ ≤ 1) (θ : ℝ) :
    ‖1 / Complex.sqrt (ellipticRadicand σ θ)‖ ≤
      1 / (sqrt (sectorConstant ε) * sqrt ‖σ‖) := by
  have hk := sectorConstant_pos hε hεπ
  have hr : 0 < ‖σ‖ := norm_pos_iff.mpr hσ.1
  have hlow := Real.sqrt_le_sqrt (ellipticRadicand_sector_lower hε hεπ hσ hsmall θ)
  rw [Real.sqrt_mul hk.le] at hlow
  rw [norm_div, norm_one, norm_complexSqrt]
  exact one_div_le_one_div_of_le (mul_pos (sqrt_pos.mpr hk) (sqrt_pos.mpr hr)) hlow

lemma complexJminus_sector_bound {ε : ℝ} (hε : 0 < ε) (hεπ : ε < π)
    {σ : ℂ} (hσ : σ ∈ slitSector ε) (hsmall : ‖σ‖ ≤ 1) :
    ‖complexJminus σ‖ ≤ 1 / (sqrt (sectorConstant ε) * sqrt ‖σ‖) := by
  let K := 1 / (sqrt (sectorConstant ε) * sqrt ‖σ‖)
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := π / 2) (f := fun θ => 1 / Complex.sqrt (ellipticRadicand σ θ))
    (fun θ _ => ellipticInvRoot_sector_bound hε hεπ hσ hsmall θ)
  rw [sub_zero, abs_of_nonneg (by positivity : (0 : ℝ) ≤ π / 2)] at hb
  unfold complexJminus
  rw [norm_mul, norm_div, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos pi_pos]
  calc
    _ ≤ (2 / π) * (K * (π / 2)) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by dsimp [K]; field_simp

lemma norm_sigma_mul_complexJminus_le {ε : ℝ} (hε : 0 < ε) (hεπ : ε < π)
    {σ : ℂ} (hσ : σ ∈ slitSector ε) (hsmall : ‖σ‖ ≤ 1) :
    ‖σ * complexJminus σ‖ ≤ sqrt ‖σ‖ / sqrt (sectorConstant ε) := by
  have hk := sectorConstant_pos hε hεπ
  have hr : 0 < ‖σ‖ := norm_pos_iff.mpr hσ.1
  rw [norm_mul]
  calc
    _ ≤ ‖σ‖ * (1 / (sqrt (sectorConstant ε) * sqrt ‖σ‖)) :=
      mul_le_mul_of_nonneg_left (complexJminus_sector_bound hε hεπ hσ hsmall) (norm_nonneg _)
    _ = _ := by
      have hs := sq_sqrt hr.le
      have hkn := (sqrt_pos.mpr hk).ne'
      have hrn := (sqrt_pos.mpr hr).ne'
      field_simp
      nlinarith [hs]

end CriticalFK.F03
