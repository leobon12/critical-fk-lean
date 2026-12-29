import CriticalFK.P208PlanCore
import CriticalFK.P208CarpetSide

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LQGMetric
open IGBlueprint hiding Wall
open scoped Classical ENNReal
namespace CriticalFK.P208
open S10 P202

theorem measurableSet_penetrates (U : Window) :
    MeasurableSet {A : Layer | penetrates U A} :=
  measurable_layer_hit U.isOpen

theorem off_eq_of_not_penetrates {U : Window} {A : Layer}
    (h : ¬ penetrates U A) : points U \ A.trace = points U := by
  ext z
  exact ⟨fun hz => hz.1, fun hz => ⟨hz, fun ha => h ⟨z, ha, hz⟩⟩⟩

theorem mean_eq_of_not_penetrates {U : Window} {A : Layer} {c : ℝ}
    (h : ¬ penetrates U A)
    (hl : ∀ n, CellIndex U A n → A.label n = c) (φ : Test U) :
    (∫ z, layerMean U A z * φ z) = ∫ z, c * φ z := by
  apply integral_congr_ae
  apply ae_of_all
  intro z
  change layerMean U A z * φ z = c * φ z
  by_cases hz : z ∈ points U
  · obtain ⟨n, hn⟩ := exists_cell
      (show z ∈ points U \ A.trace by rw [off_eq_of_not_penetrates h]; exact hz)
    rw [layerMean_of_mem hn, hl n (index_of_mem hn)]
  · have he : φ z = 0 := image_eq_zero_of_notMem_tsupport
      (fun hh => hz (φ.tsupport_subset hh))
    simp [he]

/-- The discarded alternative retains precisely a scalar multiple of the
original Gaussian field law. This is proved before any normalization or
conditioning on penetration, including when its mass is zero. -/
theorem nonpenetrating_field_marginal {U : Window} (hU : IsDirichletDomain U)
    {c : ℝ} {P : Measure (Fld U × Layer)} (hP : ThinComparison U c c P) :
    (P.restrict {x | ¬ penetrates U x.2}).map Prod.fst =
      P {x | ¬ penetrates U x.2} • gffLaw U (fun _ => c) := by
  letI := hP.prob
  have hG := canonical_pair_coupling hU c
  letI := hG.1
  letI : IsProbabilityMeasure (gffLaw U (fun _ => c)) := by
    rw [← hG.2.1]; infer_instance
  haveI : IsFiniteMeasure
      (P {x | ¬ penetrates U x.2} • gffLaw U (fun _ => c)) :=
    ⟨by simp only [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
        exact measure_lt_top _ _⟩
  apply Lib.N22_1.fld_measure_eq_of_char
  intro φ
  have hm : MeasurableSet {A : Layer | ¬ penetrates U A} :=
    (measurableSet_penetrates U).compl
  have hcis : Measurable (fun T : Fld U => cis (T φ)) :=
    Lib.N27_1Fin.cis_cont.measurable.comp (measurable_distOn_apply φ)
  rw [integral_map measurable_fst.aemeasurable hcis.aestronglyMeasurable,
    integral_smul_measure,
    Lib.N27_4.integral_cis_gffLaw (admissible_of_dirichlet hU)
      (locallyIntegrableOn_const c)]
  change (∫ x in Prod.snd ⁻¹' {A | ¬ penetrates U A}, cis (x.1 φ) ∂ P) = _
  rw [hP.thin _ hm φ]
  have he : (fun x : Fld U × Layer =>
      charGaussian (∫ z, layerMean U x.2 z * φ z)
        (greenCov (points U \ x.2.trace) φ φ)) =ᵐ[P.restrict
          (Prod.snd ⁻¹' {A | ¬ penetrates U A})]
      fun _ => charGaussian (∫ z, c * φ z) (greenCov (points U) φ φ) := by
    filter_upwards [ae_restrict_of_ae hP.labels,
      ae_restrict_mem (measurable_snd hm)] with x hx he
    have hn : ¬ penetrates U x.2 := he
    have hl : ∀ n, CellIndex U x.2 n → x.2.label n = c := by
      intro n hi
      simpa only [if_neg hn] using hx n hi
    rw [mean_eq_of_not_penetrates hn hl, off_eq_of_not_penetrates hn]
  rw [integral_congr_ae he, integral_const]
  simp only [measureReal_def, Measure.restrict_apply_univ]
  rfl

end CriticalFK.P208
