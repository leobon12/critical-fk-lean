import CriticalFK.P206GridRecords
import CriticalFK.P206GaussianExhaustion
import IGBlueprint.Lib.N30_2ReadIndependence

/-! Finite-window identities determine conditional characters for completed
records, including records which are only almost everywhere measurable. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
namespace CriticalFK.P206
open Lib

/-- Finite integrals can be checked on the fibres of a countable readout.
Only null measurability of the fibres is needed. -/
theorem integral_eq_of_countable_fibres
    {Ω I : Type*} [MeasurableSpace Ω] [Countable I] {μ : Measure Ω}
    {i : Ω → I} (hi : ∀ j, NullMeasurableSet {x | i x = j} μ)
    {F H : Ω → ℂ} (hF : Integrable F μ) (hH : Integrable H μ)
    (he : ∀ j, (∫ x in {x | i x = j}, F x ∂μ) =
      ∫ x in {x | i x = j}, H x ∂μ) :
    (∫ x, F x ∂μ) = ∫ x, H x ∂μ := by
  have hu : (⋃ j, {x | i x = j}) = Set.univ := by ext x; simp
  have hd : Pairwise (fun j k : I => AEDisjoint μ {x | i x = j} {x | i x = k}) := by
    intro j k hjk
    apply Disjoint.aedisjoint
    exact Set.disjoint_left.mpr fun x hx hx' => hjk (hx.symm.trans hx')
  have hf' := integral_iUnion_ae hi hd hF.integrableOn
  have hh' := integral_iUnion_ae hi hd hH.integrableOn
  rw [hu, setIntegral_univ] at hf' hh'
  rw [hf', hh']
  exact tsum_congr he

theorem condExp_record_of_integrals
    {Ω Y : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace Y]
    {μ : Measure Ω} [IsFiniteMeasure μ] {R : Ω → Y}
    (hR : AEMeasurable R μ) {F : Ω → ℂ} (hF : Integrable F μ)
    {k : Y → ℂ} (hk : Measurable k) (hki : Integrable (fun x => k (R x)) μ)
    (h : ∀ E : Set Y, MeasurableSet E →
      (∫ x in R ⁻¹' E, F x ∂μ) = ∫ x in R ⁻¹' E, k (R x) ∂μ) :
    (μ[F | readSigma μ R]) =ᵐ[μ] fun x => k (R x) := by
  obtain ⟨g, hg, he⟩ := N25_1.aemeasurable_comp_readSigma hR hk
  have hgi : Integrable g μ := hki.congr he
  have hle := N30_2ReadIndependence.readSigma_le_ambient (P := μ) R
  have hce : g =ᵐ[μ] μ[F | readSigma μ R] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hle hF
      (fun _ _ _ => hgi.integrableOn) (fun A hA _ => ?_)
      hg.stronglyMeasurable.aestronglyMeasurable
    obtain ⟨T, ⟨E, hE, rfl⟩, hAT⟩ :=
      N30_2ReadIndependence.known_of_readSigma (P := μ) R hA
    have hAT' : A =ᵐ[μ] R ⁻¹' E := hAT.mono fun _ hx => propext hx
    rw [setIntegral_congr_set hAT', setIntegral_congr_set hAT']
    exact (integral_congr_ae (ae_restrict_of_ae he.symm)).trans (h E hE).symm
  exact hce.symm.trans he.symm

theorem condExp_gaussian_record
    {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    {μ : Measure Ω} [IsFiniteMeasure μ] {R : Ω → Y}
    (hR : AEMeasurable R μ) {F : Ω → ℝ} (hF : AEMeasurable F μ)
    {a v : Y → ℝ} (ha : Measurable a) (hv : Measurable v)
    (hv0 : ∀ᵐ x ∂μ, 0 ≤ v (R x))
    (h : ∀ E : Set Y, MeasurableSet E →
      (∫ x in R ⁻¹' E, cis (F x) ∂μ) =
        ∫ x in R ⁻¹' E, charGaussian (a (R x)) (v (R x)) ∂μ) :
    (μ[fun x => cis (F x) | readSigma μ R]) =ᵐ[μ]
      fun x => charGaussian (a (R x)) (v (R x)) := by
  have hcis : Continuous cis := by unfold cis; fun_prop
  have hc : Continuous (fun y : ℝ × ℝ => charGaussian y.1 y.2) := by
    unfold charGaussian; fun_prop
  have hk : Measurable (fun y => charGaussian (a y) (v y)) :=
    hc.measurable.comp (ha.prodMk hv)
  apply condExp_record_of_integrals hR
    (Integrable.of_bound (hcis.measurable.comp_aemeasurable hF).aestronglyMeasurable
      1 (ae_of_all _ fun _ => (N27_1Fin.norm_cis_one _).le)) hk _ h
  apply Integrable.of_bound (hk.comp_aemeasurable hR).aestronglyMeasurable 1
  filter_upwards [hv0] with x hx
  change ‖charGaussian (a (R x)) (v (R x))‖ ≤ 1
  rw [N21_3.norm_charGaussian_cm]
  exact Real.exp_le_one_iff.mpr (by linarith)

end CriticalFK.P206
