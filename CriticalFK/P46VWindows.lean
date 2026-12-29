import CriticalFK.P53ConformalClass
import CriticalFK.P46FixedComparison

/-! Buffered conformal maps transfer the whole pinned observation law. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P46

theorem reference_comp_buffered {U V U' V' : Window} {ψ : ℂ → ℂ}
    (hψ : MoT.ConfOnto ψ V U) (hψ' : MoT.Conf ψ V' U')
    (hUc : IsCompact (closure (points U))) (hVc : IsCompact (closure (points V)))
    (_hUU' : closure (points U) ⊆ points U')
    (hVV' : closure (points V) ⊆ points V')
    (hU'b : Bornology.IsBounded (points U')) (hne : (points V).Nonempty)
    (ρ : Test U) (hρ : (∫ z : ℂ, ρ z) = 1)
    (σ : Test V) (hσ : (∫ z : ℂ, σ z) = 1) :
    (S01.pinnedReference U ρ).map (fun h => S01.pin σ (MoT.S03F1.comp V ψ h)) ≪
      S01.pinnedReference V σ := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_ball (0 : ℂ)).mp hVc.isBounded
  let A : Window := V' ⊓ P02.disk 0 R
  have hVA : closure (points V) ⊆ points A := fun z hz => ⟨hVV' hz, hR hz⟩
  have hAV' : A ≤ V' := inf_le_left
  have hAψ := MoT.S03S2.conf_mono hψ' hAV'
  let B := chartImage hAψ
  have hAB : MoT.ConfOnto ψ A B := confOnto_chartImage hAψ
  have hAB' : B ≤ U' := image_subset_iff.mpr hAψ.maps
  have hK := hVc.image_of_continuousOn (hψ'.diff.continuousOn.mono hVV')
  have hKU : closure (points U) ⊆ ψ '' closure (points V) := by
    apply closure_minimal _ hK.isClosed
    rw [← hψ.2.image_eq]
    exact image_mono subset_closure
  have hUB : closure (points U) ⊆ points B :=
    hKU.trans (image_mono hVA)
  have hAn : (points A).Nonempty := hne.mono (subset_closure.trans hVA)
  have hBn : (points B).Nonempty := hAn.image ψ
  have hAg : Greenian A := ⟨hAn, LQGMetric.zbAdmissible_of_isBounded
    (Metric.isBounded_ball.subset (show points A ⊆ Metric.ball 0 R from inf_le_right))⟩
  have hBg : Greenian B := ⟨hBn, LQGMetric.zbAdmissible_of_isBounded (hU'b.subset hAB')⟩
  exact P53.reference_comp_ac hAB hAg hBg ⟨hVc, hVA⟩ ⟨hUc, hUB⟩ hne hψ ρ hρ σ hσ

theorem pinned_comp_of_buffer {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) {U V U' V' : Window} {ψ : ℂ → ℂ}
    (h : Ω → Fld U) (hh : Measurable h)
    (hψ : MoT.ConfOnto ψ V U) (hψ' : MoT.Conf ψ V' U')
    (hUc : IsCompact (closure (points U))) (hVc : IsCompact (closure (points V)))
    (hUU' : closure (points U) ⊆ points U')
    (hVV' : closure (points V) ⊆ points V')
    (hU'b : Bornology.IsBounded (points U')) (hne : (points V).Nonempty)
    (ρ : Test U) (hρ : (∫ z : ℂ, ρ z) = 1)
    (σ : Test V) (hσ : (∫ z : ℂ, σ z) = 1)
    (hac : P.map (fun ω => S01.pin ρ (h ω)) ≪ S01.pinnedReference U ρ) :
    P.map (fun ω => S01.pin σ (MoT.S03F1.comp V ψ (h ω))) ≪ S01.pinnedReference V σ := by
  have hm := (P40.measurable_pin σ).comp (MoT.S03F1.measurable_comp hψ.conf)
  have ha := (hac.map hm).trans
    (reference_comp_buffered hψ hψ' hUc hVc hUU' hVV' hU'b hne ρ hρ σ hσ)
  erw [Measure.map_map hm ((P40.measurable_pin ρ).comp hh)] at ha
  simpa only [Function.comp_def, P53.pin_comp_pin hψ.conf ρ σ hσ] using ha

end CriticalFK.P46
