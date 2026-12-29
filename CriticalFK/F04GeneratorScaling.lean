import CriticalFK.F04Integrals
import CriticalFK.F04Algebra

/-! # Homogeneity and the full corner generator at every positive starting pair. -/

noncomputable section
open MeasureTheory Set Filter Topology

namespace CriticalFK.F04
namespace Scaling

theorem integrand_scale (k : ℕ) {S : ℝ} (hS : S ≠ 0) (u : ℝ) :
    (((S + u) ^ k)⁻¹ - (S ^ k)⁻¹) / u ^ 2 =
      (S ^ (k + 2))⁻¹ * IntegralCalculation.integrand k (u / S) := by
  have h1 : S + u = S * (1 + u / S) := by field_simp
  have h2 : u ^ 2 = S ^ 2 * (u / S) ^ 2 := by field_simp
  rw [h1, h2]
  simp only [IntegralCalculation.integrand, mul_pow, mul_inv_rev, div_eq_mul_inv,
    pow_add]
  ring

theorem integral_scale (k : ℕ) {S : ℝ} (hS : S ≠ 0) (a b : ℝ) :
    (∫ u in a..b, (((S + u) ^ k)⁻¹ - (S ^ k)⁻¹) / u ^ 2) =
      (S ^ (k + 1))⁻¹ * ∫ u in a / S..b / S, IntegralCalculation.integrand k u := by
  simp_rw [integrand_scale k hS]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_div _ hS]
  simp only [smul_eq_mul, pow_add, pow_one, mul_inv_rev, pow_two]
  field_simp

theorem truncation_scale (k : ℕ) {S : ℝ} (hS : S ≠ 0) (l ε R : ℝ) :
    generalSideTruncation k S l ε R =
      (S ^ (k + 1))⁻¹ * killedSideTruncation k (l / S) (ε / S) (R / S) := by
  unfold generalSideTruncation killedSideTruncation
  rw [integral_scale k hS, integral_scale k hS]
  simp only [neg_div, IntegralCalculation.integrand]
  have ht : (S ^ k)⁻¹ / l = (S ^ (k + 1))⁻¹ * (1 / (l / S)) := by
    simp only [pow_add, pow_one, mul_inv_rev, div_eq_mul_inv]
    field_simp
  rw [ht]
  ring

theorem cutoff_scale {S : ℝ} (hS : 0 < S) :
    Tendsto (fun p : ℝ × ℝ => (p.1 / S, p.2 / S))
      ((𝓝[>] (0 : ℝ)) ×ˢ atTop) ((𝓝[>] (0 : ℝ)) ×ˢ atTop) := by
  have he : Tendsto (fun ε : ℝ => ε / S) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (tendsto_id.div_const S) : Tendsto (fun ε : ℝ => ε / S) (𝓝[>] 0) (𝓝 (0 / S)))
    · filter_upwards [self_mem_nhdsWithin] with ε he
      exact div_pos he hS
  exact (he.comp tendsto_fst).prodMk ((tendsto_id.atTop_div_const hS).comp tendsto_snd)

theorem side_generator {k : ℕ} {S l a : ℝ} (hS : 0 < S)
    (h : HasKilledSideGenerator k (l / S) a) :
    Tendsto (fun p : ℝ × ℝ => generalSideTruncation k S l p.1 p.2)
      ((𝓝[>] (0 : ℝ)) ×ˢ atTop) (𝓝 ((S ^ (k + 1))⁻¹ * a)) := by
  have hh := (h.comp (cutoff_scale hS)).const_mul ((S ^ (k + 1))⁻¹)
  exact hh.congr fun p => (truncation_scale k hS.ne' l p.1 p.2).symm

end Scaling

/-- `A(S⁻²) = 0` for the killed pair, at every point of the open quadrant. -/
theorem corner_harmonic_generator {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    HasCornerGenerator 2 x y 0 := by
  unfold HasCornerGenerator
  have hS : 0 < x + y := add_pos hx hy
  have hxn : 0 < x / (x + y) := div_pos hx hS
  have hyn : 0 < y / (x + y) := div_pos hy hS
  have hsum : x / (x + y) + y / (x + y) = 1 := by
    rw [← add_div, div_self hS.ne']
  have hL := Scaling.side_generator hS
    (harmonic_side_generator hxn (by linarith : x / (x + y) < 1))
  have hR := Scaling.side_generator hS
    (harmonic_side_generator hyn (by linarith : y / (x + y) < 1))
  have hv := ((hL.add hR).div_const 2)
  have hc := harmonic_sum hxn hyn hsum
  have hz : ((x + y) ^ (2 + 1))⁻¹ * harmonicSideValue (x / (x + y)) +
      ((x + y) ^ (2 + 1))⁻¹ * harmonicSideValue (y / (x + y)) = 0 := by
    rw [← mul_add, hc, mul_zero]
  simpa only [hz, zero_div] using hv

/-- `A(S⁻¹) = -1/(2xy)`, with the exact Lévy normalization. -/
theorem corner_perimeter_generator {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    HasCornerGenerator 1 x y (-(1 / (2 * x * y))) := by
  unfold HasCornerGenerator
  have hS : 0 < x + y := add_pos hx hy
  have hxn : 0 < x / (x + y) := div_pos hx hS
  have hyn : 0 < y / (x + y) := div_pos hy hS
  have hsum : x / (x + y) + y / (x + y) = 1 := by
    rw [← add_div, div_self hS.ne']
  have hL := Scaling.side_generator hS
    (drift_side_generator hxn (by linarith : x / (x + y) < 1))
  have hR := Scaling.side_generator hS
    (drift_side_generator hyn (by linarith : y / (x + y) < 1))
  have hv := ((hL.add hR).div_const 2)
  have hc := drift_sum hxn hyn hsum
  have hz : (((x + y) ^ (1 + 1))⁻¹ * driftSideValue (x / (x + y)) +
      ((x + y) ^ (1 + 1))⁻¹ * driftSideValue (y / (x + y))) / 2 =
      -(1 / (2 * x * y)) := by
    rw [← mul_add, hc]
    field_simp
    ring
  simpa only [hz] using hv

end CriticalFK.F04
