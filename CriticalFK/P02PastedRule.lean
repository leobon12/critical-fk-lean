import CriticalFK.P02CertifiedAtlas
import CriticalFK.P02CoverMeasurable
import IGBlueprint.Lib.N21_2FieldSequence

/-! A single measurable rule, defined before choosing a field law. On every
input covered by certified disks it is exactly their finite-chain distance. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P02

variable {R : MetricRule} {C : PatchTests} (hC : PatchCertificates R C)

def pastedRule : MetricRule := fun U η =>
  if hc : HasCertifiedCover C U η then
    ⟨fun p => chainDistance (certifiedRule R C) η p.1 p.2,
      continuous_certified_chain hC U η hc⟩
  else R U η

theorem pastedRule_of_cover {U : Window} {η : Fld U}
    (hc : HasCertifiedCover C U η) (x y : U) :
    pastedRule hC U η (x, y) = chainDistance (certifiedRule R C) η x y := by
  simp only [pastedRule, dif_pos hc, ContinuousMap.coe_mk]

theorem measurable_pastedRule (hR : ∀ U, Measurable (R U)) (U : Window) :
    Measurable (pastedRule hC U) := by
  let : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  apply ContinuousMap.measurable_iff_eval.mpr
  intro p
  have he : (fun η => pastedRule hC U η p) = fun η =>
      if HasCertifiedCover C U η then chainDistance (certifiedRule R C) η p.1 p.2
      else R U η p := by
    funext η
    simp only [pastedRule]
    split_ifs <;> rfl
  rw [he]
  exact Measurable.ite (measurableSet_hasCertifiedCover hC.measurable U)
    (measurable_chainDistance _ (measurable_certifiedRule R hR C hC.measurable) U p.1 p.2)
    ((ContinuousMap.measurable_eval p).comp (hR U))

theorem pastedRule_shift (ξ : ℝ)
    (hR : ∀ U (h : Fld U) c p,
      R U (shift h c) p = ENNReal.ofReal (Real.exp (ξ * c)) * R U h p)
    (U : Window) (η : Fld U) (c : ℝ) (p : U × U) :
    pastedRule hC U (shift η c) p =
      ENNReal.ofReal (Real.exp (ξ * c)) * pastedRule hC U η p := by
  by_cases hc : HasCertifiedCover C U η
  · rw [pastedRule_of_cover hC ((hasCertifiedCover_shift hC U η c).mpr hc),
      pastedRule_of_cover hC hc]
    exact chainDistance_shift _ ξ (certifiedRule_shift ξ R C hR hC.invariant) η c p.1 p.2
  · have hn := mt (hasCertifiedCover_shift hC U η c).mp hc
    simp only [pastedRule, dif_neg hc, dif_neg hn, hR]

theorem pastedRule_geometry {U : Window} {η : Fld U} (hc : HasCertifiedCover C U η) :
    IsLocalLengthMetric (pastedRule hC U η) := by
  obtain ⟨d, he, hd⟩ := certified_chain_geometry hC U η hc
  have he' : pastedRule hC U η = d := ContinuousMap.ext fun p =>
    (pastedRule_of_cover hC hc p.1 p.2).trans (he p.1 p.2).symm
  rwa [he']

theorem CertificateBasis.self_cover {U : Window} {η : Fld U}
    (h : CertificateBasis (fun r => C (diskWindow r)) U η) :
    HasCertifiedCover C U η := by
  simpa only [IGBlueprint.Lib.N21_2.restrictField_self] using h.cover (V := U) le_rfl

theorem ae_pastedRule_geometry {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (U : Window) (h : Ω → Fld U)
    (hh : LocallyAC U P h) : ∀ᵐ ω ∂P, IsLocalLengthMetric (pastedRule hC U (h ω)) := by
  filter_upwards [ae_certificateBasis hC.disks P U h hh] with ω hω
  exact pastedRule_geometry hC hω.self_cover

end CriticalFK.P02
