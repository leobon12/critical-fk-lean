import CriticalFK.S01StatementsLocalLaws
import Mathlib.MeasureTheory.Measure.GiryMonad

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P52
open S01

theorem measurable_boundedRestriction {Ω : Type} [MeasurableSpace Ω]
    {M : Ω → Measure ℂ} (hM : Measurable M) {K : Set ℂ} (hK : MeasurableSet K) :
    Measurable (fun ω => (1 + M ω K)⁻¹ • (M ω).restrict K) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp only [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hs]
  exact (measurable_const.add ((Measure.measurable_coe hK).comp hM)).inv.mul
    ((Measure.measurable_coe (hs.inter hK)).comp hM)

theorem boundedMeanMeasure_apply {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) {M : Ω → Measure ℂ} (hM : Measurable M)
    {K N : Set ℂ} (hK : MeasurableSet K) (hN : MeasurableSet N) :
    boundedMeanMeasure P M K N = ∫⁻ ω, (1 + M ω K)⁻¹ * M ω (N ∩ K) ∂P := by
  rw [boundedMeanMeasure, Measure.bind_apply hN
    (measurable_boundedRestriction hM hK).aemeasurable]
  simp only [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hN]

theorem boundedMeanMeasure_univ_le {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) {M : Ω → Measure ℂ} (hM : Measurable M)
    {K : Set ℂ} (hK : MeasurableSet K) :
    boundedMeanMeasure P M K univ ≤ P univ := by
  rw [boundedMeanMeasure_apply P hM hK MeasurableSet.univ]
  simp only [univ_inter]
  calc (∫⁻ ω, (1 + M ω K)⁻¹ * M ω K ∂P) ≤ ∫⁻ _ω, (1 : ℝ≥0∞) ∂P := by
         apply lintegral_mono
         intro ω
         calc (1 + M ω K)⁻¹ * M ω K ≤ (1 + M ω K)⁻¹ * (1 + M ω K) := by
                gcongr
                exact le_add_self
           _ ≤ 1 := ENNReal.inv_mul_le_one _
    _ = P univ := by simp

theorem boundedMeanMeasure_null_iff {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) {M : Ω → Measure ℂ} (hM : Measurable M)
    {K N : Set ℂ} (hK : MeasurableSet K) (hN : MeasurableSet N)
    (hNK : N ⊆ K) (hfin : ∀ᵐ ω ∂P, M ω K < ⊤) :
    boundedMeanMeasure P M K N = 0 ↔ ∀ᵐ ω ∂P, M ω N = 0 := by
  rw [boundedMeanMeasure_apply P hM hK hN, inter_eq_left.mpr hNK,
    lintegral_eq_zero_iff]
  · constructor
    · intro H
      filter_upwards [H, hfin] with ω hω hf
      have hc : (1 + M ω K)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr
        (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hf.ne⟩)
      exact (mul_eq_zero.mp hω).resolve_left hc
    · intro H
      filter_upwards [H] with ω hω
      simp [hω]
  · exact (measurable_const.add ((Measure.measurable_coe hK).comp hM)).inv.mul
      ((Measure.measurable_coe hN).comp hM)

/-- Tonelli may use bounded masses, without assuming any first moment. -/
theorem boundedMeanMeasure_ac_of_fixed_null {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) {M : Ω → Measure ℂ} (hM : Measurable M)
    {K : Set ℂ} (hK : MeasurableSet K)
    (H : ∀ N : Set ℂ, MeasurableSet N → N ⊆ K → volume N = 0 →
      ∀ᵐ ω ∂P, M ω N = 0) : boundedMeanMeasure P M K ≪ volume := by
  apply Measure.AbsolutelyContinuous.mk
  intro N hN h0
  rw [boundedMeanMeasure_apply P hM hK hN]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [H (N ∩ K) (hN.inter hK) inter_subset_right
    (measure_mono_null inter_subset_left h0)] with ω hω
  simp [hω]

#print axioms boundedMeanMeasure_null_iff
#print axioms boundedMeanMeasure_ac_of_fixed_null
end CriticalFK.P52
