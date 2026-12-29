import CriticalFK.P52CylinderChart

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint Function
open scoped ENNReal NNReal Classical
namespace CriticalFK.P52
open S01 MoT.Anc

theorem randomField_chart_area (H : L2_2)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {U V : Window} {X : Ω → Fld U} (hX : Measurable X)
    (HD : LocGFF U (P.map X)) {f : ℂ → ℂ} (hf : MoT.Conf f V U) :
    ∀ᵐ ω ∂P, criticalChaos (MoT.chg 2 V f (X ω)) =
      pullArea V f (criticalChaos (X ω)) := by
  let W : Window := ⟨f '' points V, MoT.S03A4.conf_opn hf _ subset_rfl V.isOpen⟩
  have hW : W ≤ U := image_subset_iff.mpr hf.maps
  have hfw : MoT.ConfOnto f V W := ⟨hf.diff, hf.inj.bijOn_image⟩
  have hr := Lib.N2_3R.measurable_restrictField hW
  have hc := MoT.measurable_chg 2 hf
  have hg := ae_of_ae_map hX.aemeasurable (P47.criticalGood_locGFF (diskStatement H) HD)
  have hgr := ae_of_ae_map hX.aemeasurable (ae_of_ae_map hr.aemeasurable
    (P47.criticalGood_locGFF (diskStatement H) (MoT.S03S2.loc_rest hW HD)))
  have hgc := ae_of_ae_map hX.aemeasurable (ae_of_ae_map hc.aemeasurable
    (P47.criticalGood_locGFF (diskStatement H) (MoT.S03S2.locGFF_chg 2 hf HD)))
  filter_upwards [hg, hgr, hgc] with ω hg hgr hgc
  have he := MoT.S03S2.chg_rest 2 hfw.conf hW (X ω)
  have hgc' : P47.CriticalGood (MoT.chg 2 V f (restrictField W (X ω))) := by
    rw [he]; exact hgc
  have hm := P53.criticalChaos_conf_of_limits hfw hgr.1 hgc'.1 hgr.2.2 hgc'.2.2
  rw [he, P47.criticalChaos_restrict hW hg] at hm
  have hlocal := P47.criticalChaos_local (MoT.chg 2 V f (X ω))
  have hmaplocal := P53.localMeasure_map_conf hfw hlocal
  have hfmeas := P53.aemeasurable_on_support hlocal.1 hf.diff.continuousOn
  have himeas := P53.aemeasurable_on_support hmaplocal.1 (P53.conf_inverse_cont hfw)
  unfold pullArea
  change _ = ((criticalChaos (X ω)).restrict (points W)).map (invFunOn f (points V))
  rw [← hm, AEMeasurable.map_map_of_aemeasurable himeas hfmeas]
  symm
  calc
    (criticalChaos (MoT.chg 2 V f (X ω))).map (invFunOn f (points V) ∘ f) =
        (criticalChaos (MoT.chg 2 V f (X ω))).map id := by
      apply Measure.map_congr
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hlocal.1] with z hz
      exact hf.inj.leftInvOn_invFunOn (not_not.1 hz)
    _ = _ := Measure.map_id

theorem cylinderChart_area (H : L2_2) (HA : L2_5)
    {V : Window} (hi : InjOn Complex.exp (points V)) :
    ∀ᵐ ω ∂shapeLaw, criticalChaos (cylinderChart V (criticalCylinderField ω)) =
      pullArea V Complex.exp (normalizedCylinderArea ω) := by
  have hm : Measurable (fun ω => chargedCylinder 2 (criticalCylinderField ω)) :=
    (P47.measurable_chargedCylinder 2).comp
      (P47.measurable_criticalCylinderField P47.measurable_lateralCritical)
  have hh := randomField_chart_area H hm charged_critical_locGFF (conf_exp_deleted hi)
  filter_upwards [hh, cylinder_area_identification HA] with ω hc ha
  simpa only [charged_exp_chart hi, ha] using hc

#print axioms randomField_chart_area
#print axioms cylinderChart_area
end CriticalFK.P52
