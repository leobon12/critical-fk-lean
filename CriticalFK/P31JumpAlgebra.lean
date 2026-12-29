import CriticalFK.P31HalfSums
import MoT.Pf.S27_F1d

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P31

lemma jump_sub {f g : ℝ≥0 → ℝ} (hf : IsCadlag f) (hg : IsCadlag g) (s : ℝ≥0) :
    MoT.Lev.jump (fun t => f t - g t) s = MoT.Lev.jump f s - MoT.Lev.jump g s := by
  rcases eq_or_ne (𝓝[<] s) ⊥ with hs | hs
  · simp [MoT.Lev.jump, leftLim_eq_of_eq_bot _ hs]
  · have : (𝓝[<] s).NeBot := ⟨hs⟩
    have he : Function.leftLim (fun t => f t - g t) s =
        Function.leftLim f s - Function.leftLim g s :=
      leftLim_eq_of_tendsto ((hf.tendsto_nhdsLT_leftLim s).sub (hg.tendsto_nhdsLT_leftLim s))
    simp only [MoT.Lev.jump, he]
    ring

lemma jump_continuous {f : ℝ≥0 → ℝ} (hf : Continuous f) (s : ℝ≥0) :
    MoT.Lev.jump f s = 0 := by
  rw [MoT.Lev.jump, hf.continuousWithinAt.leftLim_eq, sub_self]

lemma jump_halfTruncation (μ : Measure ℝ) {ν : Measure JumpSpace}
    (hfin : ∀ (n : ℕ) (t : ℝ≥0),
      ∫⁻ z in Iic t ×ˢ Ioi (cutoff n), ENNReal.ofReal z.2 ∂ν ≠ ⊤)
    (hzero : ν ({0} ×ˢ univ) = 0) (n : ℕ) (s : ℝ≥0) :
    MoT.Lev.jump (halfTruncation μ ν n) s = (MoT.Pf.S27_F1.lab ν n {s}).toReal := by
  let l : ℝ≥0 → ℝ := fun t => (t : ℝ) * ∑ k ∈ Finset.range n, bandMean μ (shell k)
  have hl : Continuous l := by fun_prop
  have he : halfTruncation μ ν n = fun t => MoT.Pf.S27_F1.Sn 0 1 ν n t - l t := by
    funext t
    simp [halfTruncation, MoT.Pf.S27_F1.Sn, MoT.Pf.S27_F1.mm,
      cutoff, MoT.Pf.S27_F1.un, l]
  rw [he, jump_sub (MoT.Pf.S27_F1.cadlag_Sn hfin n) hl.isCadlag,
    jump_continuous hl, sub_zero]
  apply MoT.Pf.S27_F1.jump_Sn hfin
  intro m
  exact measure_mono_null (prod_mono subset_rfl (subset_univ _)) hzero

end CriticalFK.P31
