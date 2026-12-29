import CriticalFK.P03CompletionCoordinates
import CriticalFK.P03CompletionLocalCharts
import CriticalFK.P03CompletionIntrinsic
import CriticalFK.P03RealizationConsequences

/-! Assembly of the completion. The two raw-chart inputs are separated from
the deterministic completion and the measurable coordinate construction. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P03
open ST2 S02

def CompactRulesAgree (ξ : Ioi (0 : ℝ)) (D : DGMetric) : Prop :=
  ∀ (f : Sphere ≃ₜ Sphere), IsMobius f → ∀ U : Window, ChartAway f U →
    ∀ᵐ s ∂(Pcrit : Measure State),
      dgLocal D U (restrictField U (localField 2 (recoordinate 2 s.1 f))) =
        fun xy => localMetric ξ D U
          (restrictField U (localField 2 (recoordinate 2 s.1 f))) xy

theorem chartAway_admissibleDisk {r : ST2.RationalDisk} (hr : AdmissibleDisk r) :
    ChartAway (Homeomorph.refl Sphere) (ST2.diskWindow r) := by
  have hs : closure ((ST2.diskWindow r : Window) : Set ℂ) ⊆
      Metric.closedBall (ST2.diskCenter r) (r.2.2 : ℝ) :=
    closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
  exact ⟨(isCompact_closedBall (ST2.diskCenter r) (r.2.2 : ℝ)).of_isClosed_subset isClosed_closure hs,
    (image_mono hs).trans hr.2⟩

theorem ae_regularRulesAgree (ξ : Ioi (0 : ℝ)) (D : DGMetric)
    (hraw : CompactRulesAgree ξ D) :
    ∀ᵐ s ∂(Pcrit : Measure State), RegularRulesAgree D s.1 (localMetric ξ D) := by
  apply ae_all_iff.mpr
  intro r
  by_cases hr : AdmissibleDisk r
  · filter_upwards [hraw (Homeomorph.refl Sphere) P46.isMobius_id
      (ST2.diskWindow r) (chartAway_admissibleDisk hr)] with s hs
    intro _
    simp only [P46.recoordinate_id] at hs
    exact hs
  · exact ae_of_all _ fun _ h => (hr h).elim

theorem exists_completed_realization
    (h6 : S01.P2_6) (h9 : S01.P2_9) (h10 : S02.L2_10) (h14 : S02.P2_14)
    (hcov : S02.C2_15_sample_covariance)
    (ξ : Ioi (0 : ℝ)) (D : DGMetric) (hD : IsCriticalDG ξ D)
    (hraw : CompactRulesAgree ξ D)
    (hconf : ∀ (U V : Window) (ψ : ℂ → ℂ), MoT.ConfOnto ψ V U →
      ChartAway (Homeomorph.refl Sphere) U → IsCompact (closure (V : Set ℂ)) →
      (∃ U' V' : Window, closure (U : Set ℂ) ⊆ (U' : Set ℂ) ∧
        closure (V : Set ℂ) ⊆ (V' : Set ℂ) ∧ MoT.Conf ψ V' U' ∧
        ChartAway (Homeomorph.refl Sphere) U') →
      ∀ᵐ s ∂(Pcrit : Measure State), ∀ (u v : V) (hu : ψ u ∈ (U : Set ℂ))
        (hv : ψ v ∈ (U : Set ℂ)),
        dgLocal D V
          (pullAdd V ψ (fun z => 2 * Real.log ‖deriv ψ z‖)
            (restrictField U (localField 2 s.1))) (u, v) =
          dgLocal D U (restrictField U (localField 2 s.1)) (⟨ψ u, hu⟩, ⟨ψ v, hv⟩)) :
    ∃ M : HMinusOne → SphereDistance, CompletedMetricRealization Pcrit D M := by
  obtain ⟨M, hm, he, hc, hs⟩ := exists_coordinate_regular_completion h6 h9 h10 hcov ξ D hD
  have ha := ae_regularRulesAgree ξ D hraw
  refine ⟨M, {
    measurable_metric := hm
    completion := he.mono fun _ h => h.1
    intrinsic := ae_completion_intrinsic h9 h10 ξ D hD M he ha
    length := ae_completion_intrinsic_length h9 h10 ξ D hD M he ha
    chart_metrics := ?_
    local_conformal_rule := hconf
    coordinate_rule := hc
    resampled_coordinate_rule := hs }⟩
  intro f hf U hU
  have hU' : (f ∘ pt) '' (U : Set ℂ) ⊆ ST2.punctured :=
    (image_mono subset_closure).trans hU.2
  filter_upwards [ae_completion_local_charts h9 h10 h14 ξ D hD M he f hf U hU',
    hraw f hf U hU] with s hi hr u v
  rw [hr]
  exact hi u v

end CriticalFK.P03
