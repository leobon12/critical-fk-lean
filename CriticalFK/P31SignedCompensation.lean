import CriticalFK.P31SignedLimits
import CriticalFK.P31SignedIntegrals
import CriticalFK.P31CompensationBalance

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P31

lemma integral_Iic_eq_Ioc {ν : Measure JumpSpace} (hzero : ν ({0} ×ˢ univ) = 0)
    {B : Set ℝ} (hB : MeasurableSet B) (f : JumpSpace → ℝ≥0∞) (t : ℝ≥0) :
    (∫⁻ z in Iic t ×ˢ B, f z ∂ν) = ∫⁻ z in Ioc 0 t ×ˢ B, f z ∂ν := by
  have hz : ν (Iic 0 ×ˢ B) = 0 :=
    measure_mono_null (prod_mono (by simp) (subset_univ _)) hzero
  rw [← Iic_union_Ioc_eq_Iic (show 0 ≤ t from zero_le), union_prod,
    lintegral_union (measurableSet_Ioc.prod hB)
      (Disjoint.set_prod_left (Iic_disjoint_Ioc le_rfl) _ _),
    Measure.restrict_eq_zero.mpr hz, lintegral_zero_measure, zero_add]

lemma signedTruncation_eq_compensatedSum {c : ℝ} (hc : 0 ≤ c) (r : Index)
    (skew : Bool) {ν : Measure JumpSpace} (hzero : ν ({0} ×ˢ univ) = 0)
    (n : ℕ) (t : ℝ≥0) :
    signedTruncation c r skew ν n t = compensatedSum c r skew ν (cutoff n) t := by
  unfold signedTruncation halfTruncation compensatedSum cutoffSum
  rw [positiveAtoms_integral _ _ measurableSet_Iic (cutoff_pos n).le,
    negativeAtoms_integral _ _ measurableSet_Iic (cutoff_pos n).le,
    integral_Iic_eq_Ioc hzero measurableSet_Ioi,
    integral_Iic_eq_Ioc hzero measurableSet_Iio]
  linear_combination (t : ℝ) * compensation_balance hc r skew n

theorem signed_compensated {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure JumpSpace} {c : ℝ} {r : Index} {skew : Bool}
    (hN : MoT.Lev.IsPoisson N (intensity c r skew) P) (hm : Measurable N) (hc : 0 ≤ c) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
      TendstoUniformlyOn (fun n => compensatedSum c r skew (N ω) (cutoff n))
        (signedLimit c r skew (N ω)) atTop (Iic T) := by
  have hz : ∀ᵐ ω ∂P, N ω ({0} ×ˢ univ) = 0 := by
    apply poisson_zero_on hN hm ((measurableSet_singleton _).prod .univ)
    rw [intensity, Measure.prod_prod, MoT.Pf.S27_F1.leb_singleton_zero, zero_mul]
  filter_upwards [signed_uniform hN hm hc, hz] with ω hu hz T
  have he : signedTruncation c r skew (N ω) =
      fun n => compensatedSum c r skew (N ω) (cutoff n) := by
    funext n t
    exact signedTruncation_eq_compensatedSum hc r skew hz n t
  rw [he] at hu
  exact hu T

end CriticalFK.P31
