import CriticalFK.P143Transfer
import CriticalFK.F04StandardBorel
import CriticalFK.P230Run

/-! Self-similarity of the raw Cauchy pair, with the paper's normalization. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical

namespace CriticalFK.P469
open F04

def scaleRaw (a : ℝ≥0) (ha : 0 < a) (w : CadlagPath) : CadlagPath :=
  ⟨fun t => (a : ℝ) • w.val (a⁻¹ * t),
    P230.cadlag_mul w.property (inv_pos.2 ha) a⟩

theorem measurable_scaleRaw (a : ℝ≥0) (ha : 0 < a) : Measurable (scaleRaw a ha) := by
  apply Measurable.subtype_mk
  apply Measurable.of_eval
  intro t
  change Measurable (fun w : CadlagPath => (a : ℝ) • w.val (a⁻¹ * t))
  have he : Measurable (fun w : CadlagPath => w.val (a⁻¹ * t)) :=
    (measurable_pi_apply (a⁻¹ * t)).comp measurable_subtype_coe
  exact (measurable_const : Measurable (fun _ : CadlagPath => (a : ℝ))).smul he

theorem scaleRaw_preserving {P : Measure CadlagPath} (hP : IsCauchyPairLaw P)
    (a : ℝ≥0) (ha : 0 < a) : MeasurePreserving (scaleRaw a ha) P P := by
  obtain ⟨μ, hμ, hpair⟩ := P143.raw_pair hP
  have := hμ.prob
  let e := PathSpace.pairEquiv
  have he : P.map e = μ.prod μ := hpair.map_eq
  have hs := (P143.scale_preserving hμ a⁻¹ (inv_pos.2 ha)).prod
    (P143.scale_preserving hμ a⁻¹ (inv_pos.2 ha))
  refine ⟨measurable_scaleRaw a ha, e.measurableEmbedding.map_injective ?_⟩
  rw [Measure.map_map e.measurable (measurable_scaleRaw a ha)]
  have hc : e ∘ scaleRaw a ha =
      Prod.map (P143.scale a⁻¹ (inv_pos.2 ha)) (P143.scale a⁻¹ (inv_pos.2 ha)) ∘ e := by
    funext w
    apply Prod.ext <;> apply Subtype.ext <;> funext t <;>
      simp [e, PathSpace.pairEquiv, scaleRaw, P143.scale]
  rw [hc, ← Measure.map_map hs.measurable e.measurable, he, hs.map_eq]

theorem quadrant_smul_iff {a : ℝ} (ha : 0 < a) (z : ℝ × ℝ) :
    a • z ∈ positiveQuadrant ↔ z ∈ positiveQuadrant := by
  change (0 < a * z.1 ∧ 0 < a * z.2) ↔ (0 < z.1 ∧ 0 < z.2)
  simp only [mul_pos_iff_of_pos_left ha]

theorem quadrantExit_scale {a : ℝ≥0} (ha : 0 < a) (w : CoordinatePath) :
    quadrantExit (fun t => (a : ℝ) • w (a⁻¹ * t)) =
      (a : ℝ≥0∞) * quadrantExit w := by
  unfold quadrantExit
  rw [ENNReal.mul_iInf_of_ne (by exact_mod_cast ha.ne') ENNReal.coe_ne_top]
  apply le_antisymm
  · refine le_iInf fun t => ?_
    have hb : (a : ℝ) • w (a⁻¹ * (a * t.val)) ∉ positiveQuadrant := by
      rw [inv_mul_cancel_left₀ ha.ne']
      exact (quadrant_smul_iff (show (0 : ℝ) < a from ha) _).not.2 t.property
    exact iInf_le_of_le ⟨a * t.val, hb⟩ (by rw [ENNReal.coe_mul])
  · refine le_iInf fun t => ?_
    have hb : w (a⁻¹ * t.val) ∉ positiveQuadrant :=
      fun h => t.property ((quadrant_smul_iff (show (0 : ℝ) < a from ha) _).2 h)
    refine iInf_le_of_le ⟨a⁻¹ * t.val, hb⟩ ?_
    rw [← ENNReal.coe_mul, mul_inv_cancel_left₀ ha.ne']

theorem translated_scaleRaw (a : ℝ≥0) (ha : 0 < a) (z : ℝ × ℝ) (w : CadlagPath) :
    translatedPath ((a : ℝ) • z) (scaleRaw a ha w) =
      fun t => (a : ℝ) • translatedPath z w (a⁻¹ * t) := by
  funext t
  exact (smul_add _ _ _).symm

theorem scaleRaw_surviving {a : ℝ≥0} (ha : 0 < a) (z : ℝ × ℝ)
    (t : ℝ≥0) (w : CadlagPath) :
    survivingDensity ((a : ℝ) • z) (a * t) (scaleRaw a ha w) =
      survivingDensity z t w := by
  unfold survivingDensity
  simp only [translated_scaleRaw, quadrantExit_scale ha, ENNReal.coe_mul,
    ENNReal.mul_lt_mul_iff_right (by exact_mod_cast ha.ne') ENNReal.coe_ne_top,
    inv_mul_cancel_left₀ ha.ne']
  by_cases ht : (t : ℝ≥0∞) < quadrantExit (translatedPath z w)
  · rw [ite_eq_left ht, ite_eq_left ht]
    unfold cornerH
    simp only [quadrant_smul_iff (show (0 : ℝ) < a from ha)]
    split_ifs
    · congr 1
      change (a * z.1 + a * z.2) ^ 2 * (1 /
        (a * (translatedPath z w t).1 + a * (translatedPath z w t).2) ^ 2) = _
      rw [← mul_add, ← mul_add, mul_pow, mul_pow]
      field_simp [show (a : ℝ) ≠ 0 by exact_mod_cast ha.ne']
    · simp
  · rw [ite_eq_right ht, ite_eq_right ht]

end CriticalFK.P469

#print axioms CriticalFK.P469.scaleRaw_preserving
#print axioms CriticalFK.P469.scaleRaw_surviving
