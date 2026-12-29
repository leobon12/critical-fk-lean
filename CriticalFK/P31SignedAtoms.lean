import CriticalFK.P31SignedJumpSeparation
import CriticalFK.P31MarkedJumpAlgebra
import CriticalFK.P31SignedLimits

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P31

lemma poisson_no_zero_marks {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure JumpSpace} {c r : ℝ} {skew : Bool}
    (hN : MoT.Lev.IsPoisson N (intensity c r skew) P) (hm : Measurable N) :
    ∀ᵐ ω ∂P, N ω (univ ×ˢ {0}) = 0 := by
  apply poisson_zero_on hN hm (MeasurableSet.univ.prod (measurableSet_singleton 0))
  have h0 : levyMeasure c r skew {0} = 0 := by
    have he : {x : ℝ | ¬x ≠ 0} = {0} := by ext x; simp
    simpa only [he] using ae_iff.mp (levy_ae_ne_zero c r skew)
  rw [intensity, Measure.prod_prod, h0, mul_zero]

lemma jump_signedLimit (c r : ℝ) (skew : Bool) (ν : Measure JumpSpace)
    (hf : IsCadlag (halfLimit (halfMeasure (c * positiveWeight skew r) r) (positiveAtoms ν)))
    (hg : IsCadlag (halfLimit (halfMeasure c r) (negativeAtoms ν))) (t : ℝ≥0) :
    MoT.Lev.jump (signedLimit c r skew ν) t =
      MoT.Lev.jump (halfLimit (halfMeasure (c * positiveWeight skew r) r) (positiveAtoms ν)) t -
        MoT.Lev.jump (halfLimit (halfMeasure c r) (negativeAtoms ν)) t := by
  have hd : Continuous (fun s : ℝ≥0 => (s : ℝ) * cutoffDrift c r skew 1) := by fun_prop
  unfold signedLimit
  rw [jump_add (f := fun s => halfLimit (halfMeasure (c * positiveWeight skew r) r)
    (positiveAtoms ν) s - halfLimit (halfMeasure c r) (negativeAtoms ν) s) (hf.sub hg) hd.isCadlag, jump_sub hf hg, jump_continuous hd, add_zero]

theorem signed_atoms {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure JumpSpace} {c : ℝ} (hc : 0 < c) (r : Index) (skew : Bool)
    (hN : MoT.Lev.IsPoisson N (intensity c r skew) P) (hm : Measurable N) :
    ∀ᵐ ω ∂P, N ω = MoT.Lev.markMeasure
      {t | MoT.Lev.jump (signedLimit c r skew (N ω)) t ≠ 0}
      (MoT.Lev.jump (signedLimit c r skew (N ω))) := by
  have hr : 0 < (r : ℝ) := lt_of_lt_of_le zero_lt_one r.property.1
  have hr2 : (r : ℝ) < 2 := lt_of_le_of_lt r.property.2 (by norm_num)
  have hf := half_cadlag (positiveAtoms_poisson hN) (measurable_positiveAtoms.comp hm)
    (mul_pos hc (positiveWeight_pos skew r)).le hr hr2
  have hg := half_cadlag (negativeAtoms_poisson hN) (measurable_negativeAtoms.comp hm) hc.le hr hr2
  filter_upwards [signed_half_atoms hc r skew hN hm, poisson_no_zero_marks hN hm, hf, hg]
    with ω ha hz hf hg
  have hj : MoT.Lev.jump (signedLimit c r skew (N ω)) = fun t =>
      MoT.Lev.jump (halfLimit (halfMeasure (c * positiveWeight skew r) r) (positiveAtoms (N ω))) t -
        MoT.Lev.jump (halfLimit (halfMeasure c r) (negativeAtoms (N ω))) t :=
    funext (jump_signedLimit c r skew (N ω) hf hg)
  rw [hj]
  exact atoms_of_separated_halves hz ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2

theorem path_atoms {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure JumpSpace} {Y : Ω → Path} {c : ℝ}
    (hc : 0 < c) (r : Index) (skew : Bool)
    (hN : MoT.Lev.IsPoisson N (intensity c r skew) P) (hm : Measurable N)
    (he : ∀ᵐ ω ∂P, eval (Y ω) = signedLimit c r skew (N ω)) :
    ∀ᵐ ω ∂P, N ω = jumpMeasure (Y ω) := by
  filter_upwards [signed_atoms hc r skew hN hm, he] with ω ha he
  simpa only [jumpMeasure, he] using ha

end CriticalFK.P31
