import CriticalFK.P60PullBump
import CriticalFK.P11SphereBasic
import IGBlueprint.Lib.N76_1FinChart
import MoT.S03S2H

noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal Classical

namespace CriticalFK.P60
open IGBlueprint IGBlueprint.Lib MoT MoT.Anc MoT.SRO3 MoT.S06O2
open N76_1Fin

def chartBall (n : ℕ) : Window := ballW 0 (n + 1)

def BallChart (h : PlaneField) : Prop :=
  ∀ n : ℕ, ∃ (g : Fld (chartBall n)) (b : ℂ → ℝ),
    ChartGood g ∧ ContinuousOn b (points (chartBall n)) ∧
      restrictField (chartBall n) h = g + regular (chartBall n) b

theorem ballChart_ae : ∀ᵐ h ∂S01.wholePlaneLaw, BallChart h := by
  apply ae_all_iff.2
  intro n
  obtain ⟨Z, u, hZ, hu, he⟩ := S03S2.split_cell S03F1.Flat.plane
    (S03S2.free_pinned .plane S03F1.circ_pin.1).2 (.disk 0 (n + 1)) le_top le_top
  change LQGMetric.IsZeroBoundaryGFF (chartBall n) Z _ at hZ
  have hbound : Bornology.IsBounded (points (chartBall n)) := isBounded_ball
  have hm := N25_2.map_eq_gffLaw_zero (LQGMetric.zbAdmissible_of_isBounded hbound) hZ
  have hg : ∀ᵐ h ∂S01.wholePlaneLaw, ChartGood (Z h) := by
    apply ae_of_ae_map hZ.measurable.aemeasurable
    change ∀ᵐ g ∂(gaussField ⊤ (S03F1.pinKer S03F1.kerC S03F1.circ)).map Z,
      ChartGood (U := chartBall n) g
    exact hm.symm ▸ step_chart _ hbound
  filter_upwards [he, hg] with h he hg
  refine ⟨Z h, u h, hg, ?_, he⟩
  obtain ⟨g, c, hc, hu⟩ := hu h
  rw [hu]
  apply ContinuousOn.add _ continuousOn_const
  rcases hc with hc | rfl
  · exact fun w hw => (hc w hw).1.continuousAt.continuousWithinAt
  · exact continuousOn_const

/-- A global reference field with simultaneous chart readings, plus a function
continuous away from the original sphere mark. -/
def SphereChart (h : PlaneField) : Prop :=
  ∃ (g : PlaneField) (b : ℂ → ℝ), BallChart g ∧ LocallyIntegrable b ∧
    ContinuousOn b ({0}ᶜ : Set ℂ) ∧ h = g + regular ⊤ b

theorem sphereChart_add {h : PlaneField} (hh : SphereChart h) {b : ℂ → ℝ}
    (hb : LocallyIntegrable b) (hc : ContinuousOn b ({0}ᶜ : Set ℂ)) :
    SphereChart (h + regular ⊤ b) := by
  obtain ⟨g, a, hg, ha, hac, rfl⟩ := hh
  refine ⟨g, fun z => a z + b z, hg, ha.add hb, hac.add hc, ?_⟩
  rw [S03S2.reg_add (ha.locallyIntegrableOn _) (hb.locallyIntegrableOn _), add_assoc]

theorem sphereChart_shift {h : PlaneField} (hh : SphereChart h) (c : ℝ) :
    SphereChart (shift h c) :=
  sphereChart_add hh continuous_const.locallyIntegrable continuousOn_const

theorem lateral_chart_ae : ∀ᵐ h ∂gaussField ⊤ latC, SphereChart h := by
  obtain ⟨R, mR, lR, he⟩ := S03S2.lat_plane
  rw [he]
  have mu : Measurable fun p : PlaneField × ℂ => -(R p.1 (Real.log ‖p.2‖)) :=
    ((continuous_eval : Continuous fun p : C(ℝ, ℝ) × ℝ => p.1 p.2).measurable.comp
      ((mR.comp measurable_fst).prodMk
        (Real.measurable_log.comp (measurable_norm.comp measurable_snd)))).neg
  apply S15O3.ae_map_law (S03S2.meas_sum measurable_id mu (fun g => (lR g).neg)).aemeasurable
  filter_upwards [ballChart_ae] with g hg
  exact ⟨g, _, hg, (lR g).neg, (S03S2.log_cont (R g)).neg, rfl⟩

theorem sphereChart_radField {Y : PlaneField} (hY : SphereChart Y)
    (γ : ℝ) {X : ℝ → ℝ} (hX : GoodPath X) : SphereChart (radField γ X Y) := by
  apply sphereChart_add hY (locInt_rad γ hX)
  have hlog : ContinuousOn (fun z : ℂ => Real.log ‖z‖) ({0}ᶜ : Set ℂ) :=
    continuous_norm.continuousOn.log (fun z hz => norm_ne_zero_iff.2 hz)
  exact (hX.1.comp_continuousOn hlog).sub (continuousOn_const.mul hlog)

theorem sphere_chart_ae (γ W A : ℝ) : ∀ᵐ h ∂sphereAt γ W A, SphereChart h := by
  apply P11.withSize_ae (MoT.S04C3.meas_sphere γ)
  have hh : ∀ᵐ h ∂maxZeroC γ (coneDrift γ W), SphereChart h := by
    apply S15O3.ae_map_law (MoT.S04C3.aem_zero latC γ zero_le_one _)
    filter_upwards [ae_good_sample latC,
      Measure.quasiMeasurePreserving_snd.ae lateral_chart_ae] with p hp hY
    exact sphereChart_radField hY γ (GoodPath.add_const (hat_good zero_le_one _ hp) 0)
  exact hh.mono fun h hh c => sphereChart_shift hh c

end CriticalFK.P60
