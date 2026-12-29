import CriticalFK.P47Measurability

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P47
open S01

theorem goodChaos_smul {U : Window} {μ : Measure ℂ} (hμ : GoodChaos U μ)
    {c : ℝ≥0∞} (hc : positiveFinite c) : GoodChaos U (c • μ) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · simp [Measure.smul_apply, hμ.1.1]
  · intro K hK hKU
    exact ENNReal.mul_lt_top hc.2 (hμ.1.2 K hK hKU)
  · intro z
    simp [Measure.smul_apply, hμ.2.1 z]
  · intro V hV hVU hne
    exact ENNReal.mul_pos hc.1.ne' (hμ.2.2 V hV hVU hne).ne'

/-- Display (2.5), including its measurable maps and normalized area law. -/
theorem E2_5_of (h : CriticalFK.S01.L2_5) : CriticalFK.S01.E2_5 := by
  refine ⟨measurable_criticalCylinderField h.1,
    measurable_normalizedCylinderArea h.1, ?_⟩
  filter_upwards [h.2.1] with ω hω
  obtain ⟨-, hg, hpos, hzero, hpole⟩ := hω
  have hi : positiveFinite (criticalTotal ω)⁻¹ :=
    ⟨ENNReal.inv_pos.mpr hpos.2.ne, ENNReal.inv_lt_top.mpr hpos.1⟩
  refine ⟨rfl, rfl, ?_, goodChaos_smul hg hi, ?_, ?_⟩
  · constructor
    exact ENNReal.inv_mul_cancel hpos.1.ne' hpos.2.ne
  · rw [normalizedCylinderArea, Measure.map_smul _ ?_, Measure.smul_apply, hzero]
    · simp
    · exact (show Continuous pt from OnePoint.continuous_coe).measurable.aemeasurable
  · rw [normalizedCylinderArea, Measure.map_smul _ ?_, Measure.smul_apply, hpole]
    · simp
    · exact (show Continuous pt from OnePoint.continuous_coe).measurable.aemeasurable

end CriticalFK.P47
