import CriticalFK.P206Conditioning
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! Centering a conditional Gaussian character requires only bounded
characters, so it is valid without moments of the biased field. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
namespace CriticalFK.P206
open Lib

theorem cis_sub_factor (a b : ℝ) : cis (a - b) = cis (-b) * cis a := by
  rw [show a - b = -b + a by ring, N21_2.cis_add]

theorem centered_character (a v : ℝ) :
    cis (-a) * charGaussian a v = charGaussian 0 v := by
  unfold cis charGaussian
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem condExp_centered_gaussian
    {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {G : MeasurableSpace Ω} (hG : G ≤ mΩ)
    {F a v : Ω → ℝ} (hF : AEMeasurable F μ) (ha : Measurable[G] a)
    (hc : (μ[fun x => cis (F x) | G]) =ᵐ[μ]
      fun x => charGaussian (a x) (v x)) :
    (μ[fun x => cis (F x - a x) | G]) =ᵐ[μ]
      fun x => charGaussian 0 (v x) := by
  have hcis : Continuous cis := by unfold cis; fun_prop
  have hi : Integrable (fun x => cis (F x)) μ :=
    Integrable.of_bound (hcis.measurable.comp_aemeasurable hF).aestronglyMeasurable
      1 (ae_of_all _ fun _ => (N27_1Fin.norm_cis_one _).le)
  have hp := condExp_aestronglyMeasurable_bilin_of_bound
    (ContinuousLinearMap.mul ℝ ℂ) hG
    (hcis.measurable.comp ha.neg).stronglyMeasurable.aestronglyMeasurable hi 1
    (ae_of_all μ fun _ => (N27_1Fin.norm_cis_one _).le)
  simp only [ContinuousLinearMap.mul_apply'] at hp
  simp_rw [cis_sub_factor]
  exact hp.trans (hc.mono fun x hx => by
    change cis (-a x) * μ[fun x => cis (F x) | G] x = charGaussian 0 (v x)
    rw [hx, centered_character])

theorem condExp_centered_gaussian_tower
    {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {H G : MeasurableSpace Ω} (hHG : H ≤ G) (hG : G ≤ mΩ)
    {F a v : Ω → ℝ} (hF : AEMeasurable F μ) (ha : Measurable[G] a)
    (hv : AEStronglyMeasurable[H] (fun x => charGaussian 0 (v x)) μ)
    (hc : (μ[fun x => cis (F x) | G]) =ᵐ[μ]
      fun x => charGaussian (a x) (v x)) :
    (μ[fun x => cis (F x - a x) | H]) =ᵐ[μ]
      fun x => charGaussian 0 (v x) := by
  have hn := @condExp_centered_gaussian Ω mΩ μ _ G hG F a v hF ha hc
  have hi : Integrable (fun x => charGaussian 0 (v x)) μ :=
    integrable_condExp.congr hn
  exact (condExp_condExp_of_le hHG hG).symm.trans
    ((condExp_congr_ae hn).trans (condExp_of_aestronglyMeasurable'
      (hHG.trans hG) hv hi))

end CriticalFK.P206
