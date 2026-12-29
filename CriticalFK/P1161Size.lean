import CriticalFK.P594Exact
import CriticalFK.P1311Mass
import CriticalFK.P85ConstrainedProof
import CriticalFK.P82Scaling
import CriticalFK.P445

/-! P1161: the freely mixed pair at perimeter scale B(n+1) has n+1 edges with probability
at least of order 1/n. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P1161
open S03 I01

theorem E3_7_proved : S03.E3_7 := by
  have hcd := P75.U3_criticalDisk_of P73.E3_3_of
  exact P81.E3_7_of (P81.U3_densityLimit_of hcd
    (P77.U3_endpoint_of (P76.U3_hilbertSetup_of (P76.U3_resolvent_of hcd P73.E3_3_of)) hcd)) hcd

theorem constrained : S03.U3_constrained :=
  P85.U3_constrained_of (P82.U3_scaling_of P494.disk_bounds E3_7_proved P445.E3_8_proved)

/-! The cut of the maps of one size. -/

theorem size_readCode (P : ℝ) (n : ℕ) :
    ((palmSource.restrict (P594.sizeSet n)).withDensity (palmWeight P)).map P659.readCode =
      (P191.fillingIntensity (n+1)).withDensity (P659.cutBias P (n+1)) := by
  apply Measure.ext_of_singleton
  intro c
  have hm : Measurable (fun z : PalmSample =>
      palmWeight P z * Measure.dirac (P659.readCode z) {c}) :=
    (P659.palmWeight_measurable P).mul
      ((measurable_of_countable (fun d : P191.CutCode => Measure.dirac d {c})).comp
        P659.readCode_measurable)
  rw [P659.weighted_map_atom _ _ _ P659.readCode_measurable, P594.palmSource_restrict,
    lintegral_map hm (P191.measurable_sigma_in n), P659.finite_weighted_atom P660.ring_law,
    withDensity_apply _ .of_discrete, lintegral_singleton]

theorem size_mass (P : ℝ) (n : ℕ) :
    ∫⁻ x in P594.sizeSet n, palmWeight P x ∂palmSource =
      ∑' p : ℕ × ℕ, if 0 < p.1 ∧ centralWindow p.1 p.2 then
        ENNReal.ofReal (perimeterDensity P p.1 * ringKernel p.1 p.2) *
          independentDisks p.1 p.2 (volumeConstraint (n+1) p.1 p.2) else 0 := by
  have h := congrArg (fun μ : Measure P191.CutCode => μ univ) (size_readCode P n)
  rw [Measure.map_apply P659.readCode_measurable .univ, preimage_univ,
    withDensity_apply _ .univ, Measure.restrict_univ] at h
  rw [h, ← Measure.tsum_indicator_apply_singleton _ _ .univ]
  simp_rw [indicator_univ]
  rw [ENNReal.tsum_sigma']
  refine tsum_congr fun p => ?_
  obtain ⟨k, l⟩ := p
  simp_rw [P659.biasedIntensity_atom]
  by_cases hk : 0 < k ∧ centralWindow k l
  · rw [ite_eq_left hk]
    have hp : IsProbabilityMeasure (ringWordLaw k l) := (P660.ring_law.2.2.2 k l).1
    have hq : IsProbabilityMeasure (independentDisks k l) := (P660.ring_law.2.2.2 k l).2.1
    have e : independentDisks k l (volumeConstraint (n+1) k l) =
        ringFillings k l {q | q.2 ∈ volumeConstraint (n+1) k l} := by
      rw [show {q : RingWord k l × (Disk k × Disk l) | q.2 ∈ volumeConstraint (n+1) k l} =
        univ ×ˢ volumeConstraint (n+1) k l by ext; simp, ringFillings, Measure.prod_prod,
        measure_univ, one_mul]
    rw [e, ← Measure.tsum_indicator_apply_singleton _ _ .of_discrete, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun q => ?_
    by_cases hv : q.2 ∈ volumeConstraint (n+1) k l
    · rw [ite_eq_left ⟨hk.1, hk.2, hv⟩, indicator_of_mem (by exact hv)]
    · rw [ite_eq_right fun h => hv h.2.2, indicator_of_notMem (by exact hv), mul_zero]
  · rw [ite_eq_right hk]
    exact ENNReal.tsum_eq_zero.2 fun q => ite_eq_right fun h => hk ⟨h.1, h.2.1⟩

end CriticalFK.P1161
