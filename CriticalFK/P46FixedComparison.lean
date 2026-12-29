import CriticalFK.P46Transfer
import CriticalFK.P02ConformalFields
import CriticalFK.P02InternalLocal
import CriticalFK.P54Local
import CriticalFK.P53ConformalClass

/-! Fixed-parameter local comparisons used as measurable sections of L2.8. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P46
open P02

theorem locallyAC_restrict {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {U V : Window}
    (h : Ω → Fld U) (hh : LocallyAC U P h) (hVU : V ≤ U) :
    LocallyAC V P (fun ω => restrictField V (h ω)) := by
  have hm := (Lib.N2_3R.measurable_restrictField hVU).comp hh.1
  apply (LocalACBridge_of P V _ hm).mp
  have ha := P54.localAC_restrict ((LocalACBridge_of P U h hh.1).mpr hh) V hVU
  simpa only [Measure.map_map (Lib.N2_3R.measurable_restrictField hVU) hh.1,
    Function.comp_def] using ha

def chartImage {U W : Window} {f : ℂ → ℂ} (hf : MoT.Conf f U W) : Window :=
  ⟨f '' points U, SmallGammaGeodesics.CC.isOpen_image_conf U.isOpen hf.diff hf.inj⟩

theorem confOnto_chartImage {U W : Window} {f : ℂ → ℂ} (hf : MoT.Conf f U W) :
    MoT.ConfOnto f U (chartImage hf) := ⟨hf.diff, hf.inj.bijOn_image⟩

theorem locallyAC_chg_into
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {U W : Window} {f : ℂ → ℂ} (hf : MoT.Conf f U W)
    (h : Ω → Fld W) (hh : LocallyAC W P h) :
    LocallyAC U P (fun ω => MoT.chg 2 U f (h ω)) := by
  have hIW : chartImage hf ≤ W := image_subset_iff.mpr hf.maps
  have honto : SupercriticalConformalCovariance.IsConformalBijection f U (chartImage hf) :=
    ⟨hf.diff, hf.inj.bijOn_image⟩
  let h' : Ω → Fld (chartImage hf) := fun ω => restrictField (chartImage hf) (h ω)
  have hh' : LocallyAC (chartImage hf) P h' := locallyAC_restrict P h hh hIW
  have H := P53.localAC_chg ((LocalACBridge_of P _ h' hh'.1).mpr hh')
    (confOnto_chartImage hf) 2
  have hm := (MoT.measurable_chg 2 (confOnto_chartImage hf).conf).comp hh'.1
  have H' : LocallyAC U P (fun ω => MoT.chg 2 U f (h' ω)) := by
    apply (LocalACBridge_of P U _ hm).mp
    simpa only [Measure.map_map (MoT.measurable_chg 2 (confOnto_chartImage hf).conf)
      hh'.1, Function.comp_def] using H
  simpa only [h', MoT.S03S2.chg_rest 2 (confOnto_chartImage hf).conf hIW] using H'

theorem fixed_chart_domination
    (ξ : Ioi (0 : ℝ)) (D : DGMetric) (M : MetricRule)
    (hM : LocalMetricSystem ξ D M) (hcov : FixedConformalCovariance M)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {U V W : Window} (h : Ω → Fld W) (hh : LocallyAC W P h)
    (f g ψ : ℂ → ℂ) (hf : MoT.Conf f U W) (hg : MoT.Conf g V W)
    (hψ : MoT.Conf ψ V U) (he : EqOn (f ∘ ψ) g (points V)) :
    ∀ᵐ ω ∂P, ∀ x y : V,
      M U (MoT.chg 2 U f (h ω))
        (⟨ψ x, hψ.maps x.2⟩, ⟨ψ y, hψ.maps y.2⟩) ≤
      M V (MoT.chg 2 V g (h ω)) (x, y) := by
  let H : Ω → Fld U := fun ω => MoT.chg 2 U f (h ω)
  have hH : LocallyAC U P H := locallyAC_chg_into P hf h hh
  let Z := chartImage hψ
  have hZU : Z ≤ U := image_subset_iff.mpr hψ.maps
  have hψZ : SupercriticalConformalCovariance.IsConformalBijection ψ V Z :=
    ⟨hψ.diff, hψ.inj.bijOn_image⟩
  have hψC : MoT.Conf ψ V Z := (confOnto_chartImage hψ).conf
  have hC := hcov V Z ψ hψZ P (fun ω => restrictField Z (H ω))
    (locallyAC_restrict P H hH hZU)
  have hR := hM.restriction P U Z hZU H hH
  have hF (ω : Ω) : SupercriticalConformalCovariance.confPullbackField 2 hψZ
      (restrictField Z (H ω)) = MoT.chg 2 V g (h ω) := by
    rw [confPullbackField_eq_chg hψZ, MoT.S03S2.chg_rest 2 hψC hZU]
    dsimp [H]
    rw [MoT.chg_comp 2 hf hψ]
    exact MoT.S03S2.chg_congr' 2 he (h ω)
  filter_upwards [hM.local_length P U H hH, hR, hC] with ω hL hR hC x y
  rw [hF] at hC
  rw [hC x y, ← hR ⟨ψ x, hψZ.2.mapsTo x.2⟩ ⟨ψ y, hψZ.2.mapsTo y.2⟩]
  exact distance_le_internalDistance _ hL _ _ _

end CriticalFK.P46
