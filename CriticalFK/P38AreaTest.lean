import CriticalFK.P38CellMass

/-! Area is one fixed smooth test mass: choose the test in a larger
bounded ambient window and make it equal to one on the original disk. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal Classical

namespace CriticalFK.P38

theorem measurable_window_volume : Measurable fun V : Window => volume (points V) :=
  measurable_measure_prodMk_left (ν := (volume : Measure ℂ)) P201.meas_mem2

theorem exists_area_test {U : Window} (hU : Bornology.IsBounded (points U)) :
    ∃ (B : Window) (φ : Test B), Bornology.IsBounded (points B) ∧ U ≤ B ∧
      (∀ z, 0 ≤ φ z) ∧ ∀ z ∈ points U, φ z = 1 := by
  obtain ⟨R, _, hR⟩ := hU.closure.subset_ball_lt 0 0
  let B : Window := ⟨Metric.ball (0 : ℂ) R, Metric.isOpen_ball⟩
  have hK : IsCompact (closure (points U)) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hU.closure
  have hKB : closure (points U) ⊆ points B := hR
  obtain ⟨φ, hφ, hone⟩ := InteractingSLE.Sobolev.exists_cutoff_testOn (D := B) hK hKB
  exact ⟨B, φ, Metric.isBounded_ball, subset_closure.trans hKB,
    fun z => (hφ z).1, fun z hz => hone (subset_closure hz)⟩

theorem testMass_eq_area {B U V : Window} {φ : Test B}
    (hφ : ∀ z ∈ points U, φ z = 1) (hV : V ≤ U) :
    testMass φ V = (volume (points V)).toReal := by
  calc
    _ = ∫ z in points V, (1 : ℝ) :=
      setIntegral_congr_fun V.isOpen.measurableSet fun z hz => hφ z (hV hz)
    _ = _ := by simp [Measure.real]

theorem ofReal_testMass_sq_eq_area_sq {B U V : Window}
    (hU : Bornology.IsBounded (points U)) {φ : Test B}
    (hφ : ∀ z ∈ points U, φ z = 1) (hV : V ≤ U) (a : ℝ) :
    ENNReal.ofReal (a ^ 2 * testMass φ V ^ 2) =
      ENNReal.ofReal (a ^ 2) * volume (points V) ^ 2 := by
  have hv : volume (points V) ≠ ∞ := (hU.subset hV).measure_lt_top.ne
  rw [testMass_eq_area hφ hV, ENNReal.ofReal_mul (sq_nonneg _),
    ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hv]

#print axioms exists_area_test

end CriticalFK.P38
