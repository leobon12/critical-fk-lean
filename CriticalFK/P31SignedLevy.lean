import CriticalFK.P31SignedLimits
import CriticalFK.P31ShiftReadout
import CriticalFK.P31PoissonReadout

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P31

def signedWindow (c r : ℝ) (skew : Bool) (u : ℝ≥0) (ν : Measure JumpSpace) : ℝ :=
  halfWindow (halfMeasure (c * positiveWeight skew r) r) u (positiveAtoms ν) -
    halfWindow (halfMeasure c r) u (negativeAtoms ν) +
      (u : ℝ) * cutoffDrift c r skew 1

lemma measurable_signedWindow (c r : ℝ) (skew : Bool) (u : ℝ≥0) :
    Measurable (signedWindow c r skew u) :=
  (((measurable_halfWindow _ _).comp measurable_positiveAtoms).sub
    ((measurable_halfWindow _ _).comp measurable_negativeAtoms)).add_const _

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {N : Ω → Measure JumpSpace} {c : ℝ} {r : Index} {skew : Bool}

lemma signed_good (hN : MoT.Lev.IsPoisson N (intensity c r skew) P)
    (hm : Measurable N) (hc : 0 ≤ c) :
    ∀ᵐ ω ∂P, HalfGood (positiveAtoms (N ω)) ∧ HalfGood (negativeAtoms (N ω)) ∧
      (∀ T, TendstoUniformlyOn
        (fun n => halfTruncation (halfMeasure (c * positiveWeight skew r) r) (positiveAtoms (N ω)) n)
        (halfLimit (halfMeasure (c * positiveWeight skew r) r) (positiveAtoms (N ω))) atTop (Iic T)) ∧
      (∀ T, TendstoUniformlyOn
        (fun n => halfTruncation (halfMeasure c r) (negativeAtoms (N ω)) n)
        (halfLimit (halfMeasure c r) (negativeAtoms (N ω))) atTop (Iic T)) := by
  have hr0 : 0 < (r : ℝ) := lt_of_lt_of_le zero_lt_one r.property.1
  have hr2 : (r : ℝ) < 2 := lt_of_le_of_lt r.property.2 (by norm_num)
  have hp := positiveAtoms_poisson hN
  have hn := negativeAtoms_poisson hN
  have hmp := measurable_positiveAtoms.comp hm
  have hmn := measurable_negativeAtoms.comp hm
  have hcp := mul_nonneg hc (positiveWeight_pos skew r).le
  exact (half_good_ae hp hmp hcp hr0).and ((half_good_ae hn hmn hc hr0).and
    ((half_uniform hp hmp hcp hr0 hr2).and (half_uniform hn hmn hc hr0 hr2)))

theorem signed_indep (hN : MoT.Lev.IsPoisson N (intensity c r skew) P)
    (hm : Measurable N) (hc : 0 ≤ c) :
    HasIndepIncrements (fun t ω => signedLimit c r skew (N ω) t) P := by
  apply poisson_readout_indep hN hm (measurable_signedWindow c r skew)
  intro s t hst
  filter_upwards [signed_good hN hm hc] with ω hg
  unfold signedWindow signedLimit
  rw [positiveAtoms_time_restrict _ measurableSet_Ioc,
    negativeAtoms_time_restrict _ measurableSet_Ioc,
    halfWindow_eq _ hg.1.1 hg.2.2.1 hst,
    halfWindow_eq _ hg.2.1.1 hg.2.2.2 hst, NNReal.coe_sub hst]
  ring

theorem signed_stat (hN : MoT.Lev.IsPoisson N (intensity c r skew) P)
    (hm : Measurable N) (hc : 0 ≤ c) {s t : ℝ≥0} (hst : s ≤ t) :
    IdentDistrib (fun ω => signedLimit c r skew (N ω) t - signedLimit c r skew (N ω) s)
      (fun ω => signedLimit c r skew (N ω) (t - s)) P P := by
  apply poisson_readout_stat hN hm (measurable_signedLimit c r skew) _ hst
  intro a b hab
  filter_upwards [signed_good hN hm hc] with ω hg
  unfold signedLimit
  rw [positiveAtoms_shift, negativeAtoms_shift,
    halfLimit_shift_eq _ hg.1.1 hg.2.2.1 hab,
    halfLimit_shift_eq _ hg.2.1.1 hg.2.2.2 hab, NNReal.coe_sub hab]
  ring

theorem signed_levy (hN : MoT.Lev.IsPoisson N (intensity c r skew) P)
    (hm : Measurable N) (hc : 0 ≤ c) :
    MoT.Lev.IsLevy (fun t ω => signedLimit c r skew (N ω) t) P where
  meas t := ((measurable_signedLimit c r skew t).comp hm).aemeasurable
  zero := signed_zero hN hm hc
  indep := signed_indep hN hm hc
  stat _ _ hst := signed_stat hN hm hc hst
  cadlag := signed_cadlag hN hm hc

end CriticalFK.P31
