import CriticalFK.P31Intensity
import MoT.S04J0

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P31

def poissonSum {S : Type*} [MeasurableSpace S] (f : S → ℝ) (ν : Measure S) : ℝ :=
  (∫⁻ x, ENNReal.ofReal (f x) ∂ν).toReal -
    (∫⁻ x, ENNReal.ofReal (-f x) ∂ν).toReal

lemma measurable_poissonSum {S : Type*} [MeasurableSpace S] {f : S → ℝ}
    (hf : Measurable f) : Measurable (poissonSum f) :=
  (Measure.measurable_lintegral hf.ennreal_ofReal).ennreal_toReal.sub
    (Measure.measurable_lintegral hf.neg.ennreal_ofReal).ennreal_toReal

lemma poissonSum_piece {S : Type*} [MeasurableSpace S] {f : S → ℝ}
    (hf : Measurable f) (k : ℕ) (x : ℕ → S) :
    poissonSum f (MoT.POIA.piece (k, x)) = ∑ j ∈ Finset.range k, f (x j) := by
  unfold poissonSum
  rw [MoT.POIA.lintegral_piece hf.ennreal_ofReal,
    MoT.POIA.lintegral_piece (f := fun x => ENNReal.ofReal (-f x)) hf.neg.ennreal_ofReal,
    ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top),
    ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top), ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : 0 ≤ f (x j)
  · rw [ENNReal.toReal_ofReal h, ENNReal.ofReal_of_nonpos (neg_nonpos.mpr h)]
    simp
  · have hn := le_of_not_ge h
    rw [ENNReal.ofReal_of_nonpos hn, ENNReal.toReal_ofReal (neg_nonneg.mpr hn)]
    simp

lemma poisson_piece_law {Ω : Type*} {S : Type} [MeasurableSpace Ω] [MeasurableSpace S]
    [Inhabited S] {P : Measure Ω} {M : Measure S} [IsFiniteMeasure M]
    {N : Ω → Measure S} (hN : MoT.Lev.IsPoisson N M P) (hm : Measurable N) :
    IdentDistrib N MoT.POIA.piece P
      ((poissonMeasure (M univ).toNNReal).prod
        (Measure.infinitePi fun _ : ℕ => MoT.prb M)) := by
  have h := MoT.POIA.isPoisson_piece (M univ).toNNReal (MoT.prb M)
  rw [MoT.S04J0.smul_prb] at h
  exact MoT.POIA.uniq hN h hm.aemeasurable MoT.POIA.measurable_piece.aemeasurable

/-- The generating function also for `q > 1`, where it is used for upper tails. -/
lemma poisson_generating (r : ℝ≥0) {q : ℝ≥0∞} (hq : q ≠ ⊤) :
    ∫⁻ k : ℕ, q ^ k ∂poissonMeasure r =
      ENNReal.ofReal (Real.exp ((r : ℝ) * (q.toReal - 1))) := by
  lift q to ℝ≥0 using hq
  have hc : ∀ k : ℕ, (q : ℝ≥0∞) ^ k * poissonMeasure r {k} =
      ENNReal.ofReal (Real.exp ((r : ℝ) * ((q : ℝ) - 1))) *
        poissonMeasure (r * q) {k} := by
    intro k
    rw [poissonMeasure_singleton, poissonMeasure_singleton,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_pow q.coe_nonneg, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have he : Real.exp (-(r : ℝ)) =
        Real.exp ((r : ℝ) * ((q : ℝ) - 1)) * Real.exp (-((r * q : ℝ≥0) : ℝ)) := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [he]
    push_cast
    ring
  rw [lintegral_countable']
  simp_rw [hc]
  rw [ENNReal.tsum_mul_left]
  have he : ∑' k : ℕ, poissonMeasure (r * q) {k} = 1 := by
    rw [← measure_univ (μ := poissonMeasure (r * q)), ← lintegral_one,
      lintegral_countable']
    simp
  rw [he, mul_one]
  rfl

end CriticalFK.P31
