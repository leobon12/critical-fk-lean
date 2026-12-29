import CriticalFK.P601Chart
import CriticalFK.P601Density
import CriticalFK.P601Scaling
import CriticalFK.P601Reroot
import CriticalFK.P601Gauge

/-! P601: the chart, elementary marked-disk properties, and its gauge. -/
set_option autoImplicit false
noncomputable section

namespace CriticalFK.P601

theorem E1_marks_of : CriticalFK.S49.E1_marks := by
  intro l hl
  exact ⟨(disc_basic hl).1, (disc_basic hl).2,
    measurable_mass.ennreal_toReal.aemeasurable, area_density hl,
    fun _ hs => disc_scaling hl hs, fun t => disc_reroot hl t,
    fun _ hG => measurable_disc_integral hG⟩

theorem E1_gauge_of : CriticalFK.S49.E1_gauge := gauge_of_marks E1_marks_of

#print axioms E1_chart_of
#print axioms E1_marks_of
#print axioms E1_gauge_of

end CriticalFK.P601
