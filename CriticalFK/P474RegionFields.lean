import CriticalFK.P474RegionCharts

/-! The Liouville disk in a measurable normalized region. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P474.RegionSamples
open S05
variable {X : Type} [MeasurableSpace X] (V : RegionSamples X)

def stripChart (x : X) (u : ℂ) : ℂ :=
  Complex.log (S04.uncayley (MoT.S05M2.rmap (V.region x) (V.probe x) (S04.compactify u)))

theorem stripChart_conf (x : X) : Conf (V.stripChart x) quantumStrip quantumStrip := by
  obtain ⟨⟨h1, h2⟩, -⟩ := MoT.S05M2.rmap_isNorm (V.disky x)
  have hb : points dWin = Metric.ball 0 1 := Metric.isOpen_ball.interior_eq
  have hs : points (MoT.S05M2.cpt (V.region x) (V.probe x)) ⊆ points dWin := by
    rw [hb, V.cpt_eq]
    exact V.sub x
  have hc : Conf (MoT.S05M2.rmap (V.region x) (V.probe x)) dWin dWin := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hb]; exact h1
    · rw [hb]; exact h2.injOn
    · intro z hz
      exact hs (h2.mapsTo (hb ▸ hz))
  exact P107.conf_expand.comp (hc.comp P107.conf_compactify)

theorem stripChart_meas (u : ℂ) : Measurable fun x => V.stripChart x u :=
  Complex.measurable_log.comp (P106.uncayley_meas.comp
    (MoT.S05M2.measurable_rmap.comp (V.meas.prodMk (V.probe_meas.prodMk measurable_const))))

theorem pulledDisk_meas (γ : ℝ) {d : X → S04.DiskState} (hd : Measurable d) :
    Measurable fun x => pulledDisk γ (d x) (componentChart (points (V.region x))) := by
  have hf : Measurable fun p : S04.StripField × X =>
      chg γ quantumStrip (V.stripChart p.2) p.1 :=
    MoT.S05M6.measurable_chg_family γ (U := quantumStrip) (V := quantumStrip)
      (F := V.stripChart) V.stripChart_conf (fun z _ => V.stripChart_meas z)
  have hm := ((P101.measurable_diskState γ).comp hf).comp (hd.fst.prodMk measurable_id)
  have he (x : X) : pulledDisk γ (d x) (componentChart (points (V.region x))) =
      S04.diskState γ (chg γ quantumStrip (V.stripChart x) (d x).1) := by
    have hC := V.chart x
    have hb : points dWin = Metric.ball 0 1 := Metric.isOpen_ball.interior_eq
    have c1 : Conf (componentChart (points (V.region x))) dWin dWin := by
      refine ⟨?_, ?_, ?_⟩
      · rw [hb]; exact hC.diff
      · rw [hb]; exact hC.bij.injOn
      · rw [hb]; exact fun z hz => V.sub x (hC.bij.mapsTo hz)
    unfold pulledDisk
    congr 1
    change chg γ quantumStrip (componentChart (points (V.region x)) ∘ S04.compactify)
      (chg γ dWin (Complex.log ∘ S04.uncayley) (d x).1) = _
    rw [chg_comp γ P107.conf_expand (c1.comp P107.conf_compactify)]
    refine S03S2.chg_congr' γ (fun u hu => ?_) _
    have hu' : S04.compactify u ∈ Metric.ball (0 : ℂ) 1 := hb ▸ P107.conf_compactify.maps hu
    change Complex.log (S04.uncayley (componentChart (points (V.region x)) (S04.compactify u))) = _
    rw [V.chart_eq x hu']
    rfl
  have hm' : Measurable fun x =>
      S04.diskState γ (chg γ quantumStrip (V.stripChart x) (d x).1) := hm
  convert hm' using 1
  funext x
  exact he x

end CriticalFK.P474.RegionSamples
