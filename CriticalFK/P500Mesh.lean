import CriticalFK.I01StatementsTop
import CriticalFK.P13MeshGeneric

/-! Weak convergence to the zero-mesh target implies vanishing mesh tails. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal
namespace CriticalFK.P500

theorem MeshProjection_of : I01.MeshProjection := by
  have := ST3.jointState_polish
  let : MetricSpace ST3.JointState := TopologicalSpace.metrizableSpaceMetric ST3.JointState
  intro M hM μ hμ ε hε
  have hclosed : IsClosed {x : ST3.JointWithMesh | ε ≤ (x.2 : ℝ)} :=
    isClosed_le continuous_const (NNReal.continuous_coe.comp continuous_snd)
  have hz : (ST4.targetLaw M : Measure ST3.JointWithMesh)
      {x | ε ≤ (x.2 : ℝ)} = 0 := by
    rw [ST4.targetLaw_exact_of M hM, Measure.map_apply hM hclosed.measurableSet]
    simp [Set.preimage, ST4.targetValue, not_le.mpr hε]
  have hc : Tendsto (fun n => (μ n : Measure ST3.JointWithMesh)
      {x | ε ≤ (x.2 : ℝ)}) atTop (𝓝 0) := by
    apply tendsto_of_le_liminf_of_limsup_le (a := (0 : ℝ≥0∞)) (by positivity)
    simpa only [hz] using ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hμ hclosed
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc
    (fun _ => bot_le) (fun _ => measure_mono (fun x hx => (show ε < (x.2 : ℝ) from hx).le))

end CriticalFK.P500
