import CriticalFK.P38RadiusStep

/-! A uniform bound on the expected number of generations in a fixed
multiplicative conformal-radius interval. The bound is independent of the
root, its initial conformal radius, its boundary height, and the marked point. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory Metric IGBlueprint
open scoped Classical ENNReal

namespace CriticalFK.P38
open S10

theorem exists_uniform_scale_occupation (h : S43.U6_1a) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∃ p : ℝ≥0∞, 0 < p ∧ p ≤ 1 ∧
      ∀ U : Window, S43.BoundedDisk U → ∀ z ∈ points U, ∀ c a b : ℝ,
        q * b ≤ a →
        (∑' n, (gffLaw U (fun _ => c)) {k | a ≤ pointRadius U c z n k ∧
          pointRadius U c z n k < b}) ≤ p⁻¹ := by
  obtain ⟨q, hq0, hq1, p, hp0, hp1, hc⟩ := exists_uniform_radius_contraction h
  refine ⟨q, hq0, hq1, p, hp0, hp1, ?_⟩
  intro U hU z hz c a b hab
  have : IsProbabilityMeasure (gffLaw U (fun _ => c)) :=
    P202.isProbability_gff (P201.adm hU.2) c
  apply decreasing_scale_occupation_ae_bound (measurable_pointRadius h.1 U c z)
    ((ae_pointRadius_pos_antitone h hU c hz).mono fun _ hk => hk.2) a b hp0.ne'
    (ne_top_of_le_ne_top ENNReal.one_ne_top hp1)
  intro n
  apply point_radius_exit_bound h hU c hz a b p (n := n)
  intro V hV hz d _ hb
  apply (hc V hV z hz d).trans
  apply measure_mono
  rintro k ⟨i, hi, hcr⟩
  exact ⟨i, hi, hcr.trans_le ((mul_le_mul_of_nonneg_left hb.le hq0.le).trans hab)⟩

#print axioms exists_uniform_scale_occupation

end CriticalFK.P38
