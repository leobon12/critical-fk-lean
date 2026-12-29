import CriticalFK.S32Assembly
import CriticalFK.P53BoundaryLocal
import CriticalFK.P53BoundaryWeyl
import CriticalFK.P53InteriorTransfer
import CriticalFK.P56BoundaryMasses
import CriticalFK.P56BoundaryPreparation
import CriticalFK.P56BoundarySubcritical
import CriticalFK.P59Probability
import CriticalFK.P62BoundaryClassLimit
import CriticalFK.P62BoundaryIdentify
import CriticalFK.P62BoundaryRadius
import CriticalFK.P62BoundaryContinuousWeights
import CriticalFK.P62Local
import CriticalFK.P94Convergence

/-! P242: **`U4_2_local_chaos`** from three named statements about the line derivative chaos:
existence, no atoms, full support. The Seneta–Heyde and the near-critical statement are
consequences of existence, the bridges R0 to R3 are proved. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P242
open S32

lemma measurable_exponential {U : Window} (α T : ℝ) :
    Measurable (fun p : Fld U × ℝ => S32.exponential (U := U) α T p.1 p.2) := by
  have hc : Measurable (fun p : Fld U × ℝ => S32.circle (U := U) p.1 p.2 T) :=
    (IGBlueprint.Lib.N76_1Readings.measurable_quantumCircle U).comp
      (measurable_fst.prodMk ((Complex.measurable_ofReal.comp measurable_snd).prodMk
        measurable_const))
  unfold S32.exponential S32.Kernel.exponential
  exact ((measurable_const.mul hc).sub measurable_const).exp

lemma measurable_addMass {U : Window} (T : ℝ) (f : C(ℝ, ℝ)) :
    Measurable (S32.addMass (U := U) 0 T f) :=
  ((f.continuous.measurable.comp measurable_snd).mul
    (measurable_exponential (U := U) _ T)).stronglyMeasurable.integral_prod_right.measurable

/-- The Seneta–Heyde normalization is part of the existence statement; its finite limit
forces the additive mass itself to vanish. -/
theorem S32_E3_SH_of (hE : CriticalFK.S32.E1_Existence) : CriticalFK.S32.E3_SH := by
  intro z r hr K hK hKD f hf
  have := P62.Boundary.diskLaw_probability z r
  have hSH := ((diskCandidate_of hE z r hr).2.2 K hK hKD f hf).2.2.1
  refine ⟨fun T => (measurable_addMass (U := S01.diskWindow z r) T f).aemeasurable, hSH, ?_⟩
  have hzero := P59.inMeasure_mul_vanishing
    (fun T => (measurable_addMass (U := S01.diskWindow z r) T f).aemeasurable.const_mul
      (Real.sqrt T)) hSH (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop)
  refine TendstoInMeasure.congr' ?_ (Filter.Eventually.of_forall fun _ => rfl) hzero
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  exact Filter.Eventually.of_forall fun h => by
    dsimp
    rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.2 hT).ne', one_mul]

/-- The near-critical limit is part of the existence statement; only the measurability of the
approximants is added. -/
theorem S32_E4_NearCritical_of (hE : CriticalFK.S32.E1_Existence) :
    CriticalFK.S32.E4_NearCritical := by
  intro z r hr K hK hKD f hf
  refine ⟨fun γ hγ => ?_, ((diskCandidate_of hE z r hr).2.2 K hK hKD f hf).2.2.2⟩
  have hm : Measurable (rawChaos γ z r) := (P56.R_Subcritical_of z r hr γ hγ).1
  have he : (fun h : Fld (S01.diskWindow z r) => ∫ x, f x ∂rawChaos γ z r h) =
      fun h => (∫⁻ x, ENNReal.ofReal (f x) ∂rawChaos γ z r h).toReal := by
    funext h
    exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf.2)
      f.continuous.aestronglyMeasurable
  have hi : Measurable (fun h : Fld (S01.diskWindow z r) => ∫ x, f x ∂rawChaos γ z r h) := by
    rw [he]
    exact ((Measure.measurable_lintegral f.continuous.measurable.ennreal_ofReal).comp hm).ennreal_toReal
  exact (hi.div_const _).aemeasurable

/-- U4.2-local-chaos, pp. 34–35. -/
theorem U4_2_local_chaos_of (h1 : CriticalFK.S32.E1_Existence)
    (h2 : CriticalFK.S32.F1_NoAtoms) (h3 : CriticalFK.S32.F3_FullSupport) :
    CriticalFK.S04.U4_2_local_chaos := by
  have hR := P62.S32_R0_ReferenceSelection_of h1
  have hT := P62.S32_R1_SignedRadius_of P56.C0_Masses_of h1 (S32_E3_SH_of h1) P56.R_Preparation_of
  exact S32.U4_2_local_chaos_of hR
    (P62.S32_R0_SelectorIdentification_of hR P56.R_Preparation_of (S32_E4_NearCritical_of h1)) hT
    (P53.R2_LocalProperties_of h2 h3 hT)
    (P53.R2_InteriorTransfer_of P94.E2_1_proved
      (P62.U2_1_SHZero_of P56.A3_Masses_of P59.E1_Existence_of P59.E3_SH_of))
    P53.R3_SubcriticalWeyl_of P62.R3_ContinuousWeights_of

end CriticalFK.P242
