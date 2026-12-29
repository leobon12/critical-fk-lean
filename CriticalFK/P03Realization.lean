import CriticalFK.P03RealizationAssembly
import CriticalFK.P03CompactChartGeometry
import CriticalFK.P46VConformal

/-! Proposition 2.16: the critical sphere metric, with the exact ST2 local
rules and with both fixed and area-sampled coordinate covariance. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P03
open ST2 S02

theorem compactRulesAgree_of (h6 : S01.P2_6) (h28 : S01.L2_8) (h10 : S02.L2_10)
    (ξ : Ioi (0 : ℝ)) (D : DGMetric) (hD : IsCriticalDG ξ D) :
    CompactRulesAgree ξ D := by
  intro f hf U hU
  by_cases hne : (U : Set ℂ).Nonempty
  · obtain ⟨V, U', V', hψ, hV, hVV', hUU', hψ', hV', he⟩ :=
      mobius_compact_chart_buffer f hf U hU
    have hfield (H : HMinusOne) :
        restrictField U (localField 2 (recoordinate 2 H f)) =
          MoT.chg 2 U (P46.planeMap f) (restrictField V (localField 2 H)) :=
      P46.recoordinate_chg H f hf hψ.conf (fun z hz => (he z hz).symm)
    filter_upwards [P46.raw_rules_crit h6 h28 h10 ξ D hD V U U' V'
      (P46.planeMap f) hψ hV hU.1 hVV' hUU' hψ' hV' hne] with s hs
    simpa only [hfield] using hs.2
  · exact ae_of_all _ fun _ => funext fun xy => (hne ⟨xy.1, xy.1.2⟩).elim

theorem P2_16_realization_of
    (h6 : S01.P2_6) (h9 : S01.P2_9) (h28 : S01.L2_8)
    (h10 : S02.L2_10) (h14 : S02.P2_14) (hcov : S02.C2_15_sample_covariance) :
    S02.P2_16_realization := by
  intro ξ D hD
  apply criticalMetric_of_exists
  apply exists_completed_realization h6 h9 h10 h14 hcov ξ D hD
    (compactRulesAgree_of h6 h28 h10 ξ D hD)
  exact P46.local_conformal_rule_crit h6 h28 ξ D hD

end CriticalFK.P03
