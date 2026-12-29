import CriticalFK.F04LocalizedGeneratorLimits
import CriticalFK.F04GeneratorScaling
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-! # The finite-cutoff integrals for zero-extended powers. -/

noncomputable section
open MeasureTheory Set Filter Topology

namespace CriticalFK.F04.Localization
open CriticalFK.F04.Semigroup

def sideIncrement (k : ℕ) (x y u : ℝ) : ℝ :=
  (killedPower k (x + u, y) - killedPower k (x, y)) / u ^ 2

lemma sideIncrement_inside (k : ℕ) {x y u : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hu : -x < u) :
    sideIncrement k x y u = (((x + y + u) ^ k)⁻¹ - ((x + y) ^ k)⁻¹) / u ^ 2 := by
  have hq : (x + u, y) ∈ positiveQuadrant := ⟨by linarith, hy⟩
  have hz : (x, y) ∈ positiveQuadrant := ⟨hx, hy⟩
  simp only [sideIncrement, killedPower, if_pos hq, if_pos hz]
  congr 3
  ring

lemma sideIncrement_outside (k : ℕ) {x y u : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hu : u ≤ -x) : sideIncrement k x y u = -((x + y) ^ k)⁻¹ / u ^ 2 := by
  have hq : (x + u, y) ∉ positiveQuadrant := fun h => by have := h.1; linarith
  have hz : (x, y) ∈ positiveQuadrant := ⟨hx, hy⟩
  simp only [sideIncrement, killedPower, if_neg hq, if_pos hz, zero_sub]

lemma sideIncrement_sym (k : ℕ) (x y u : ℝ) :
    sideIncrement k x y u + sideIncrement k x y (-u) =
      4 * (leftDifference (killedPower k) (x, y) u / (4 * u ^ 2)) := by
  simp only [sideIncrement, leftDifference, secondDifference, neg_sq, ← sub_eq_add_neg]
  ring

lemma continuousOn_power_integrand (k : ℕ) {S a b : ℝ}
    (h0 : ∀ u ∈ uIcc a b, u ≠ 0) (hS : ∀ u ∈ uIcc a b, S + u ≠ 0) :
    ContinuousOn (fun u : ℝ => (((S + u) ^ k)⁻¹ - (S ^ k)⁻¹) / u ^ 2) (uIcc a b) := by
  exact ((((continuousOn_const.add continuousOn_id).pow k).inv₀
    (fun u hu => pow_ne_zero _ (hS u hu))).sub continuousOn_const).div
      (continuousOn_id.pow 2) (fun u hu => pow_ne_zero _ (h0 u hu))

lemma continuousOn_killing_integrand (c : ℝ) {a b : ℝ}
    (h0 : ∀ u ∈ uIcc a b, u ≠ 0) :
    ContinuousOn (fun u : ℝ => -c / u ^ 2) (uIcc a b) :=
  continuousOn_const.div (continuousOn_id.pow 2) (fun u hu => pow_ne_zero _ (h0 u hu))

lemma killing_integral (c : ℝ) {a b : ℝ} (h0 : ∀ u ∈ uIcc a b, u ≠ 0) :
    (∫ u in a..b, -c / u ^ 2) = c / b - c / a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro u hu
    convert! (hasDerivAt_const u c).div (hasDerivAt_id u) (h0 u hu) using 1 <;> simp only [id_eq] <;> ring
  · exact (continuousOn_killing_integrand c h0).intervalIntegrable

theorem sideIncrement_truncation (k : ℕ) {x y ε R : ℝ} (hx : 0 < x) (hy : 0 < y)
    (he : 0 < ε) (hex : ε < x) (hxR : x ≤ R) :
    (∫ u in -R..-ε, sideIncrement k x y u) +
      (∫ u in ε..R, sideIncrement k x y u) =
        generalSideTruncation k (x + y) x ε R + ((x + y) ^ k)⁻¹ / R := by
  have hneg : -x ≤ -ε := by linarith
  have htail : -R ≤ -x := by linarith
  have hpos : ε ≤ R := hex.le.trans hxR
  have h0n : ∀ u ∈ uIcc (-x) (-ε), u ≠ 0 := by
    intro u hu
    rw [uIcc_of_le hneg] at hu
    linarith [hu.2]
  have hSn : ∀ u ∈ uIcc (-x) (-ε), x + y + u ≠ 0 := by
    intro u hu
    rw [uIcc_of_le hneg] at hu
    linarith [hu.1]
  have h0t : ∀ u ∈ uIcc (-R) (-x), u ≠ 0 := by
    intro u hu
    rw [uIcc_of_le htail] at hu
    linarith [hu.2]
  have hIn := (continuousOn_power_integrand k h0n hSn).intervalIntegrable (μ := volume)
  have hIt := (continuousOn_killing_integrand (((x + y) ^ k)⁻¹) h0t).intervalIntegrable (μ := volume)
  have hen : EqOn (fun u : ℝ => (((x + y + u) ^ k)⁻¹ - ((x + y) ^ k)⁻¹) / u ^ 2)
      (sideIncrement k x y) (uIoo (-x) (-ε)) := by
    intro u hu
    rw [uIoo_of_le hneg] at hu
    exact (sideIncrement_inside k hx hy hu.1).symm
  have het : EqOn (fun u : ℝ => -((x + y) ^ k)⁻¹ / u ^ 2)
      (sideIncrement k x y) (uIoo (-R) (-x)) := by
    intro u hu
    rw [uIoo_of_le htail] at hu
    exact (sideIncrement_outside k hx hy hu.2.le).symm
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hIt.congr_uIoo het) (hIn.congr_uIoo hen)]
  rw [← intervalIntegral.integral_congr_uIoo het,
    ← intervalIntegral.integral_congr_uIoo hen, killing_integral _ h0t]
  have hep : (∫ u in ε..R, sideIncrement k x y u) =
      ∫ u in ε..R, (((x + y + u) ^ k)⁻¹ - ((x + y) ^ k)⁻¹) / u ^ 2 := by
    apply intervalIntegral.integral_congr_Ioo_of_le hpos
    intro u hu
    exact sideIncrement_inside k hx hy (by linarith [hu.1])
  rw [hep]
  simp only [generalSideTruncation, div_neg]
  ring

#print axioms sideIncrement_truncation

end CriticalFK.F04.Localization
