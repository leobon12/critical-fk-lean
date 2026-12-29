import CriticalFK.P31SignedMeasures
import CriticalFK.P31HalfUniform
import CriticalFK.P31HalfLevy
import CriticalFK.P31Centering
import CriticalFK.P31Transport

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P31

def signedTruncation (c r : ℝ) (skew : Bool) (ν : Measure JumpSpace) (n : ℕ)
    (t : ℝ≥0) : ℝ :=
  halfTruncation (halfMeasure (c * positiveWeight skew r) r) (positiveAtoms ν) n t -
    halfTruncation (halfMeasure c r) (negativeAtoms ν) n t +
      (t : ℝ) * cutoffDrift c r skew 1

def signedLimit (c r : ℝ) (skew : Bool) (ν : Measure JumpSpace) (t : ℝ≥0) : ℝ :=
  halfLimit (halfMeasure (c * positiveWeight skew r) r) (positiveAtoms ν) t -
    halfLimit (halfMeasure c r) (negativeAtoms ν) t +
      (t : ℝ) * cutoffDrift c r skew 1

lemma measurable_signedLimit (c r : ℝ) (skew : Bool) (t : ℝ≥0) :
    Measurable fun ν => signedLimit c r skew ν t :=
  (((measurable_halfLimit _ _).comp measurable_positiveAtoms).sub
    ((measurable_halfLimit _ _).comp measurable_negativeAtoms)).add_const _

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {N : Ω → Measure JumpSpace} {c : ℝ} {r : Index} {skew : Bool}

theorem signed_uniform (hN : MoT.Lev.IsPoisson N (intensity c r skew) P)
    (hm : Measurable N) (hc : 0 ≤ c) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
      TendstoUniformlyOn (signedTruncation c r skew (N ω))
        (signedLimit c r skew (N ω)) atTop (Iic T) := by
  have hr0 : 0 < (r : ℝ) := lt_of_lt_of_le zero_lt_one r.property.1
  have hr2 : (r : ℝ) < 2 := lt_of_le_of_lt r.property.2 (by norm_num)
  have hw : 0 ≤ positiveWeight skew r := (positiveWeight_pos skew r).le
  filter_upwards [half_uniform (positiveAtoms_poisson hN) (measurable_positiveAtoms.comp hm)
      (mul_nonneg hc hw) hr0 hr2,
    half_uniform (negativeAtoms_poisson hN) (measurable_negativeAtoms.comp hm) hc hr0 hr2]
    with ω hp hn T
  have hd : TendstoUniformlyOn (fun _ : ℕ => fun t : ℝ≥0 =>
      (t : ℝ) * cutoffDrift c r skew 1)
      (fun t : ℝ≥0 => (t : ℝ) * cutoffDrift c r skew 1) atTop (Iic T) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    exact .of_forall fun _ _ _ => by simpa using hε
  exact ((hp T).sub (hn T)).add hd

theorem signed_cadlag (hN : MoT.Lev.IsPoisson N (intensity c r skew) P)
    (hm : Measurable N) (hc : 0 ≤ c) :
    ∀ᵐ ω ∂P, IsCadlag (signedLimit c r skew (N ω)) := by
  have hr0 : 0 < (r : ℝ) := lt_of_lt_of_le zero_lt_one r.property.1
  have hr2 : (r : ℝ) < 2 := lt_of_le_of_lt r.property.2 (by norm_num)
  have hw : 0 ≤ positiveWeight skew r := (positiveWeight_pos skew r).le
  filter_upwards [half_cadlag (positiveAtoms_poisson hN) (measurable_positiveAtoms.comp hm)
      (mul_nonneg hc hw) hr0 hr2,
    half_cadlag (negativeAtoms_poisson hN) (measurable_negativeAtoms.comp hm) hc hr0 hr2]
    with ω hp hn
  exact (hp.sub hn).add (show Continuous (fun t : ℝ≥0 =>
    (t : ℝ) * cutoffDrift c r skew 1) by fun_prop).isCadlag

theorem signed_zero (hN : MoT.Lev.IsPoisson N (intensity c r skew) P)
    (hm : Measurable N) (hc : 0 ≤ c) :
    ∀ᵐ ω ∂P, signedLimit c r skew (N ω) 0 = 0 := by
  have hr0 : 0 < (r : ℝ) := lt_of_lt_of_le zero_lt_one r.property.1
  have hr2 : (r : ℝ) < 2 := lt_of_le_of_lt r.property.2 (by norm_num)
  have hw : 0 ≤ positiveWeight skew r := (positiveWeight_pos skew r).le
  filter_upwards [half_zero (positiveAtoms_poisson hN) (measurable_positiveAtoms.comp hm)
      (mul_nonneg hc hw) hr0 hr2,
    half_zero (negativeAtoms_poisson hN) (measurable_negativeAtoms.comp hm) hc hr0 hr2]
    with ω hp hn
  simp [signedLimit, hp, hn]

end CriticalFK.P31
