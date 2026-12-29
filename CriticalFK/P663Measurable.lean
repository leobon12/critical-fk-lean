import CriticalFK.P663MeasurableBase
import CriticalFK.P663Span

/-! The full Palm measurability and critical disintegration obligation. -/
namespace CriticalFK.P663

theorem U5_9_measurable_of : CriticalFK.S08.U5_9_measurable := by
  refine ⟨P170.countingKernel.measurable, P170.measurable_sideArea,
    P170.measurable_logRadius, P170.measurable_normalizedMap, measurable_loopSpan, ?_,
    critical_disintegration⟩
  intro γ _
  exact measurable_pi_iff.mpr fun v =>
    (measurable_diskAreaKernel γ).comp (measurable_id.prodMk measurable_const)

#print axioms U5_9_measurable_of
end CriticalFK.P663
