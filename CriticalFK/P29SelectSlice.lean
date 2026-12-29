import CriticalFK.P29CoordinateLines
import Mathlib.MeasureTheory.Integral.Average

noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal

namespace CriticalFK.P29

/-- Select a slice of no more than average energy, while retaining any a.e.
property of slices. The total energy may be taken over the whole plane. -/
theorem exists_slice_energy_le {F : ℂ → ℝ} (hF : Integrable F)
    (hF0 : ∀ z, 0 ≤ F z) (i : Fin 2) {a b : ℝ} (hab : a < b)
    {P : ℝ → Prop} (hP : ∀ᵐ y ∂(volume : Measure ℝ), P y) :
    ∃ y ∈ Icc a b, P y ∧
      (b - a) * (∫ x : ℝ, F (coordinateLine i y x)) ≤ ∫ z, F z := by
  let G : ℝ → ℝ := fun y => ∫ x : ℝ, F (coordinateLine i y x)
  have hG : Integrable G := integrable_integral_complex_coordinate i hF
  have hvol : volume (Icc a b) ≠ 0 := by
    simp only [Real.volume_Icc, ne_eq, ENNReal.ofReal_eq_zero]
    exact not_le.mpr (sub_pos.mpr hab)
  have hpos := measure_le_setAverage_pos hvol isCompact_Icc.measure_ne_top hG.integrableOn
  obtain ⟨y, hy, hyP⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos.ne'
    (ae_restrict_of_ae hP)
  refine ⟨y, hy.1, hyP, ?_⟩
  have havg : (⨍ t in Icc a b, G t) = (b - a)⁻¹ * ∫ t in Icc a b, G t := by
    rw [setAverage_eq, Measure.real_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le), smul_eq_mul]
  have hle := mul_le_mul_of_nonneg_left hy.2 (sub_nonneg.mpr hab.le)
  rw [havg, ← mul_assoc, mul_inv_cancel₀ (sub_pos.mpr hab).ne', one_mul] at hle
  apply hle.trans
  rw [integral_complex_coordinate i F hF]
  exact setIntegral_le_integral hG
    (Eventually.of_forall fun y => integral_nonneg fun x => hF0 _)

end CriticalFK.P29
