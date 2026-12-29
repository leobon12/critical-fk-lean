import CriticalFK.S10DefsField
import IGBlueprint.Lib.N29_1Dyadic

/-! The signed field in the paper has period 4λ. Forgetting its parity gives
the period-2λ field in the unsigned construction. This is an actual quotient
map and transports the whole-plane law, not just its zero-mass marginal. -/

noncomputable section
set_option autoImplicit false
open Set MeasureTheory IGBlueprint
open scoped ENNReal

namespace CriticalFK.P38
open IGBlueprint.Lib.N21_2

def halvePeriod (r : ℝ) (h : WPField (2 * r)) : WPField r :=
  reduceField r h.rep

theorem measurable_halvePeriod {r : ℝ} (hr : 0 < r) :
    Measurable (halvePeriod r) :=
  (measurable_reduce r).comp (measurable_rep (by positivity))

theorem reduce_period_of_double {r : ℝ} {g k : PlaneField}
    (h : reduceField (2 * r) g = reduceField (2 * r) k) :
    reduceField r g = reduceField r k := by
  obtain ⟨j, hj⟩ := reduce_eq_iff.mp h
  apply reduce_eq_iff.mpr
  refine ⟨2 * j, ?_⟩
  rw [hj]
  congr 1
  push_cast
  ring

theorem halvePeriod_reduce {r : ℝ} (hr : 0 < r) (g : PlaneField) :
    halvePeriod r (reduceField (2 * r) g) = reduceField r g :=
  reduce_period_of_double (reduce_rep (by positivity) _)

theorem resonant_double {r : ℝ} {φ : PlaneTest} (hφ : resonant r φ) :
    resonant (2 * r) φ := by
  obtain ⟨n, hn⟩ := hφ
  refine ⟨2 * n, ?_⟩
  push_cast
  linear_combination 2 * hn

theorem character_halvePeriod {r : ℝ} (hr : 0 < r)
    (h : WPField (2 * r)) {φ : PlaneTest} (hφ : resonant r φ) :
    (halvePeriod r h).character φ = h.character φ :=
  character_reduce hr hφ h.rep

theorem isWPField_halvePeriod {r : ℝ} (hr : 0 < r)
    {P : Measure (WPField (2 * r))} (hP : IsWPField P) :
    IsWPField (P.map (halvePeriod r)) := by
  have := hP.1
  have hm := measurable_halvePeriod hr
  refine ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance, ?_⟩
  intro φ hφ
  rw [integral_map hm.aemeasurable (measurable_character hr hφ).aestronglyMeasurable]
  simp_rw [character_halvePeriod hr _ hφ]
  exact hP.2 φ (resonant_double hφ)

theorem wpField_halvePeriod {r : ℝ} (hr : 0 < r) :
    (wpField (2 * r)).map (halvePeriod r) = wpField r := by
  exact isWPField_unique hr
    (isWPField_halvePeriod hr (Classical.epsilon_spec (exists_isWPField (by positivity))))
    (Classical.epsilon_spec (exists_isWPField hr))

/-- Uniform phase makes every deterministic constant shift preserve the law. -/
theorem wpField_raise {r : ℝ} (hr : 0 < r) (c : ℝ) :
    (wpField r).map (fun h => h.raise c) = wpField r := by
  have hW : IsWPField (wpField r) := Classical.epsilon_spec (exists_isWPField hr)
  have := hW.1
  have hm := IGBlueprint.Lib.N29_1.measurable_modField_raise hr c
  refine isWPField_unique hr
    ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance, ?_⟩ hW
  intro φ hφ
  rw [integral_map hm.aemeasurable (measurable_character hr hφ).aestronglyMeasurable]
  have hc (h : WPField r) :
      (h.raise c).character φ = h.character φ * cis (c * mass φ) := by
    unfold ModField.raise
    rw [character_reduce hr hφ, shift_apply, cis_add]
    rfl
  simp_rw [hc]
  rw [integral_mul_const, hW.2 φ hφ]
  split_ifs with h0
  · simp [h0, cis]
  · simp

def unsignedPeriod : ℝ := 2 * S10.heightGap

theorem unsignedPeriod_pos : 0 < unsignedPeriod :=
  mul_pos (by norm_num) S10.heightGap_pos

theorem commonPeriod_eq_double : S10.commonPeriod = 2 * unsignedPeriod := by
  unfold S10.commonPeriod unsignedPeriod
  ring

/-- The cast only changes the presentation of the period, from 4λ to 2(2λ). -/
def forgetParity : S10.AuxiliaryField → WPField unsignedPeriod :=
  fun h => reduceField unsignedPeriod h.rep

theorem measurable_forgetParity : Measurable forgetParity :=
  (measurable_reduce _).comp (measurable_rep S10.commonPeriod_pos)

theorem auxiliaryLaw_forgetParity :
    S10.auxiliaryLaw.map forgetParity = wpField unsignedPeriod := by
  change (wpField S10.commonPeriod).map
    (fun h => reduceField unsignedPeriod h.rep) = _
  rw [commonPeriod_eq_double]
  exact wpField_halvePeriod unsignedPeriod_pos

theorem unsignedLaw_uniform_phase (P : Measure PlaneField) [IsProbabilityMeasure P]
    (hP : LQGMetric.IsWholePlaneGFF id P) :
    (P.prod S10.phaseLaw).map (fun x =>
      reduceField unsignedPeriod (LQGMetric.addConst x.1 (unsignedPeriod * x.2))) =
      wpField unsignedPeriod := by
  exact (IGBlueprint.Lib.N25_2.wpField_eq_model hP unsignedPeriod_pos).symm

#print axioms auxiliaryLaw_forgetParity
#print axioms unsignedLaw_uniform_phase
#print axioms wpField_raise

end CriticalFK.P38
