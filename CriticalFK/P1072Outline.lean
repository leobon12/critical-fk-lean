import CriticalFK.P1012Plan

/-! P1072: scalar reduction of the exact retained intersection kernel. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1072
open S10 P801

/-- Scalar conditional characters, using the conditional first moment for
its mean. The equalities hold only on the retained event. -/
def ScalarCharacters {Ω : Type} (J : MeasurableSpace Ω) [MeasurableSpace Ω]
    (P : Measure Ω) (U : Window) (G : Set Ω) (h : Ω → Fld U)
    (W : Ω → Window) : Prop :=
  ∀ φ : Test U, P[fun ω => cis (h ω φ) | J] =ᵐ[P.restrict G]
    fun ω => charGaussian (P[fun ω => h ω φ | J] ω)
      (greenCov (points (W ω)) φ φ)

/-- One measurable distribution realizes the scalar conditional means.
Only the success event is relevant to the prescribed characters. -/
def MeanVersion {Ω : Type} (J : MeasurableSpace Ω) [MeasurableSpace Ω]
    (P : Measure Ω) (U : Window) (G : Set Ω) (h : Ω → Fld U) : Prop :=
  ∃ g : Ω → Fld U, Measurable[J] g ∧
    ∀ φ : Test U, (fun ω => g ω φ) =ᵐ[P.restrict G] P[fun ω => h ω φ | J]

/-- Integrate scalar conditional characters over the original record.
There is no conditioning of the ambient measure on success. -/
theorem fullRecordOn_of_scalar {Ω : Type} {J : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Window} {G : Set Ω} {h : Ω → Fld U} {W : Ω → Window}
    (hJ : J ≤ mΩ) (hh : Measurable h) (hW : Measurable[J] W)
    (hG : MeasurableSet[J] G) (hsub : ∀ᵐ ω ∂P, ω ∈ G → W ω ≤ U)
    (hc : ScalarCharacters J P U G h W) (hm : MeanVersion J P U G h) :
    ∃ g : Ω → Fld U, FullRecordOn J P U G h g W := by
  obtain ⟨g, hgm, hg⟩ := hm
  refine ⟨g, hJ, hh, hgm, hW, hG, hsub, ?_⟩
  intro E hE hEG φ
  have hi : Integrable (fun ω => cis (h ω φ)) P := by
    apply Integrable.of_bound
      (((show Continuous cis by unfold cis; fun_prop).measurable.comp
        ((LQGMetric.measurable_distOn_apply φ).comp hh)).aestronglyMeasurable) 1
    exact ae_of_all _ fun ω => (IGBlueprint.Lib.N27_1Fin.norm_cis_one _).le
  rw [← setIntegral_condExp hJ hi hE]
  apply integral_congr_ae
  have hle : P.restrict E ≤ P.restrict G := Measure.restrict_mono hEG le_rfl
  filter_upwards [ae_mono hle (hc φ), ae_mono hle (hg φ)] with ω hχ hm
  rw [hχ, hm]

end CriticalFK.P1072
