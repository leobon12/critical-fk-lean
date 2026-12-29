import CriticalFK.P46VIdentification
import CriticalFK.P02LocalMetric

/-! The exact local conformal clause of the completed critical realization. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P46
open ST2

theorem local_conformal_rule_crit (h6 : S01.P2_6) (h28 : S01.L2_8)
    (ξ : Ioi (0 : ℝ)) (D : DGMetric) (hD : IsCriticalDG ξ D) :
    ∀ (U V : Window) (ψ : ℂ → ℂ), MoT.ConfOnto ψ V U →
    ChartAway (Homeomorph.refl Sphere) U → IsCompact (closure (V : Set ℂ)) →
    (∃ U' V' : Window, closure (U : Set ℂ) ⊆ (U' : Set ℂ) ∧
      closure (V : Set ℂ) ⊆ (V' : Set ℂ) ∧ MoT.Conf ψ V' U' ∧
      ChartAway (Homeomorph.refl Sphere) U') →
    ∀ᵐ s ∂(ST2.Pcrit : Measure State), ∀ (u v : V) (hu : ψ u ∈ (U : Set ℂ))
      (hv : ψ v ∈ (U : Set ℂ)),
      dgLocal D V
        (pullAdd V ψ (fun z => 2 * Real.log ‖deriv ψ z‖)
          (restrictField U (localField 2 s.1))) (u, v) =
        dgLocal D U (restrictField U (localField 2 s.1)) (⟨ψ u, hu⟩, ⟨ψ v, hv⟩) := by
  intro U V ψ hψ hU hV hb
  by_cases hne : (points V).Nonempty
  · obtain ⟨U', V', hUU', hVV', hψ', hU'⟩ := hb
    have hraw := raw_rules_crit h6 h28 P02.L2_10_of ξ D hD U V U' V' ψ hψ
      hU hV hUU' hVV' hψ' hU' hne
    have hUW : U ≤ S01.sampledPlaneWindow := subset_closure.trans (chartAway_regular hU)
    have hlocal := P54.localAC_restrict
      (P54.sampledPlane_localAC_of h6 (compact_chart_end_law h6)
        compact_chart_local_limits h28) U hUW
    rw [P54.restricted_sampledPlaneLaw U hUW] at hlocal
    have hAC := (P02.LocalACBridge_of (ST2.Pcrit : Measure State) U
      (fun s => restrictField U (localField 2 s.1)) (P54.measurable_stateField U)).mp hlocal
    have hcov := P02.P2_14_of ξ D hD V U ψ hψ (ST2.Pcrit : Measure State)
      (fun s => restrictField U (localField 2 s.1)) hAC
    filter_upwards [hraw, hcov] with s hs hc
    intro u v hu hv
    rw [← P03.confPullbackField_eq_pullAdd 2 hψ]
    erw [P02.confPullbackField_eq_chg hψ] at hc ⊢
    rw [hs.1, hs.2]
    exact hc u v
  · exact ae_of_all _ fun _ u => (hne ⟨u, u.2⟩).elim

end CriticalFK.P46
