import CriticalFK.P46VSample
import CriticalFK.P46VTransfer
import CriticalFK.P46VWindows

/-! Whole-window identification of both selectors in a buffered conformal chart. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P46
open MoT.S03S2

theorem raw_rules_crit (h6 : S01.P2_6) (h28 : S01.L2_8) (h10 : S02.L2_10)
    (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric) (hD : ST2.IsCriticalDG ξ D)
    (U V U' V' : Window) (ψ : ℂ → ℂ) (hψ : MoT.ConfOnto ψ V U)
    (hU : ST2.ChartAway (Homeomorph.refl ST2.Sphere) U)
    (hVc : IsCompact (closure (points V)))
    (hUU' : closure (points U) ⊆ points U')
    (hVV' : closure (points V) ⊆ points V') (hψ' : MoT.Conf ψ V' U')
    (hU' : ST2.ChartAway (Homeomorph.refl ST2.Sphere) U')
    (hne : (points V).Nonempty) :
    ∀ᵐ s ∂(ST2.Pcrit : Measure ST2.State),
      (ST2.dgLocal D U (restrictField U (ST2.localField 2 s.1)) =
        fun xy => S02.localMetric ξ D U (restrictField U (ST2.localField 2 s.1)) xy) ∧
      (ST2.dgLocal D V (MoT.chg 2 V ψ (restrictField U (ST2.localField 2 s.1))) =
        fun xy => S02.localMetric ξ D V
          (MoT.chg 2 V ψ (restrictField U (ST2.localField 2 s.1))) xy) := by
  have := plane_sample_probability h6
  have hUW := chartAway_regular hU
  have hU'W := subset_closure.trans (chartAway_regular hU')
  have hUD := (subset_closure.trans hUW).trans P54.sampledWindow_le_deleted
  have hUn : (points U).Nonempty := by
    simpa only [hψ.2.image_eq] using hne.image ψ
  obtain ⟨ρ, hρ⟩ := P40.exists_pin U hUn
  obtain ⟨σ, hσ⟩ := P40.exists_pin V hne
  let H : S01.ShapeSample × ℂ → Fld U :=
    fun p => restrictField U (P54.normalizedSampleField p)
  have hH : Measurable H :=
    (Lib.N2_3R.measurable_restrictField hUD).comp P54.measurable_normalizedSampleField
  have hac := compact_sample_pinned_ac h6 h28 U hU.1 hUW hUn ρ hρ
  let F : ℂ → ℝ := fun z => -(2 * Real.log ‖z‖)
  have hFU : ContinuousOn F (closure (points U)) := cylinder_charge_continuous.mono hUW
  have hFψ : ContinuousOn (fun z => F (ψ z)) (closure (points V)) :=
    cylinder_charge_continuous.comp (hψ'.diff.continuousOn.mono hVV')
      (fun z hz => hU'W (hψ'.maps (hVV' hz)))
  let G : ℂ → ℝ := fun z => MoT.corr 2 ψ z + F (ψ z)
  have hG : ContinuousOn G (closure (points V)) :=
    ((hψ'.corr_cont 2).mono hVV').add hFψ
  have haU := raw_rule_of_pinned_ac h10 ξ D hD P54.planeSampleLaw U H hH ρ hρ hac F hFU
  have hacV := pinned_comp_of_buffer P54.planeSampleLaw H hH hψ hψ' hU.1 hVc
    hUU' hVV' (hU'.1.isBounded.subset subset_closure) hne ρ hρ σ hσ hac
  have haV := raw_rule_of_pinned_ac h10 ξ D hD P54.planeSampleLaw V
    (fun p => MoT.S03F1.comp V ψ (H p))
    ((MoT.S03F1.measurable_comp hψ.conf).comp hH) σ hσ hacV G hG
  have he (k : Fld U) : MoT.chg 2 V ψ (k + regular U F) =
      MoT.S03F1.comp V ψ k + regular V G := by
    dsimp only [G]
    rw [chg_add 2 hψ.conf k (hFU.mono subset_closure), chg_eq 2 hψ.conf,
      reg_add (loc_cont (hψ.conf.corr_cont 2))
        (loc_cont (hFψ.mono subset_closure)), add_assoc]
  apply P54.planeSample_ae_state (compact_chart_end_law h6)
  filter_upwards [haU, haV, compact_sample_field h6 U (subset_closure.trans hUW)]
    with p hpU hpV hp
  rw [hp]
  refine ⟨hpU, ?_⟩
  rw [he]
  exact hpV

end CriticalFK.P46
