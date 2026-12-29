import CriticalFK.P206CenteredCharacters
import IGBlueprint.Lib.N22_1FieldChar
import IGBlueprint.Lib.N21_2ConditionalGaussian

/-! Full-plane Gaussian noise laws, including tests meeting the removed
set. Countably many characters determine one common conditional law. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
namespace CriticalFK.P206
open S10 Lib LQGMetric InteractingSLE.GFF

theorem extended_gaussian_scalar
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U W : Window} {X : Ω → Fld W} (hX : IsZBGFFExtOn U W X P) (φ : Test W) :
    P.map (fun x => X x φ) = gaussianReal 0 (greenCov (points U) φ φ).toNNReal := by
  have hg := hX.gaussian.hasGaussianLaw_eval φ
  have h := hg.map_eq_gaussianReal
  rw [hX.centered φ, ← covariance_self hg.aemeasurable, hX.covariance_eq'] at h
  exact h

theorem exists_plane_noise_law {A : Window} (hA : ZBAdmissible A) :
    ∃ ν : Measure PlaneField, IsProbabilityMeasure ν ∧ IsZBGFFExtOn A ⊤ id ν ∧
      ∀ φ : PlaneTest, (∫ T, cis (T φ) ∂ν) = charGaussian 0 (greenCov (points A) φ φ) := by
  obtain ⟨P⟩ := exists_auxiliaryProjection A hA
  let N : AuxiliaryField → PlaneField := fun J => P.map J.rep
  have hm : Measurable N := P.measurable.comp (N21_2Fin.measurable_rep commonPeriod_pos)
  let ν := auxiliaryLaw.map N
  have hν : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have hn : IsZBGFFExtOn A ⊤ id ν :=
    P.noise.of_map_eq hm measurable_id (by rw [Measure.map_id]) measurable_id
  letI := hν
  exact ⟨ν, hν, hn, extended_gaussian_character hn⟩

theorem plane_noise_condDistrib_full
    {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {N : Ω → PlaneField} {R : Ω → Y}
    (hN : AEMeasurable N μ) (hR : Measurable R)
    {A : Ω → Window} (hA : ∀ᵐ x ∂μ, ZBAdmissible (A x))
    (hc : ∀ φ : PlaneTest, (μ[fun x => cis (N x φ) | readSigma μ R]) =ᵐ[μ]
      fun x => charGaussian 0 (greenCov (points (A x)) φ φ)) :
    ∀ᵐ x ∂μ, IsZBGFFExtOn (A x) ⊤ id (condDistrib N R μ (R x)) ∧
      ∀ φ : PlaneTest, (condDistrib N R μ (R x)).map (fun T => T φ) =
        gaussianReal 0 (greenCov (points (A x)) φ φ).toNNReal := by
  letI := standardBorelSpace_distOn (⊤ : Window)
  letI : Nonempty PlaneField := ⟨0⟩
  have hchar : ∀ c : CoordJ, ∀ᵐ x ∂μ,
      (∫ T, cis (T (comb ⊤ c)) ∂condDistrib N R μ (R x)) =
        charGaussian 0 (greenCov (points (A x)) (comb ⊤ c) (comb ⊤ c)) := by
    intro c
    exact (N21_2.condExp_readSigma_condDistrib hR hN
      ((by unfold cis; fun_prop : Continuous cis).measurable.comp
        (measurable_distOn_apply _))
      (fun _ => (N27_1Fin.norm_cis_one _).le)).symm.trans (hc _)
  filter_upwards [hA, ae_all_iff.mpr hchar] with x hx hxc
  obtain ⟨ν, hν, hn, hνc⟩ := exists_plane_noise_law hx
  letI := hν
  have he : condDistrib N R μ (R x) = ν := by
    apply N22_1.fld_measure_eq_of_comb_char
    intro c
    rw [hxc c, hνc]
  rw [he]
  exact ⟨hn, extended_gaussian_scalar hn⟩

end CriticalFK.P206
