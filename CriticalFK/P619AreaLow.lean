import CriticalFK.P619Neg
import CriticalFK.P356Whole
import CriticalFK.P36Scale
import CriticalFK.P54CylinderGood
import CriticalFK.P63FreeField

/-! P619: all negative moments of the critical area of the lateral field near the point 2/3. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open MoT.Anc (ballW)
open scoped ENNReal NNReal Classical
namespace CriticalFK.P619
open S01 MoT.S03S2

/-! ## The whole-plane field -/

/-- Mass of the small disk, field on the disk. -/
def Fq (z : ℂ) (r : ℝ) (h : PlaneField) : ℝ≥0∞ := criticalChaos (restrictField (ballW z r) h) (Metric.ball z (r / 2))

theorem measurable_Fq (z : ℂ) (r : ℝ) : Measurable (Fq z r) :=
  ((Measure.measurable_coe measurableSet_ball).comp (P53.measurable_criticalChaos _)).comp (Lib.N2_3R.measurable_restrictField le_top)

theorem weyl_ge {U : Window} (T : Fld U) {g : ℂ → ℝ} (hg : ContinuousOn g (points U)) {S : Set ℂ} (hS : MeasurableSet S) (hSU : S ⊆ points U)
    {A : ℝ} (hA : ∀ w ∈ S, -A ≤ g w) : ENNReal.ofReal (Real.exp (-(2 * A))) * criticalChaos T S ≤ criticalChaos (T + regular U g) S := by
  rw [P356.weyl' _ hg]
  refine MoT.S03A9A.dens_ge hS fun w hw => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  rw [indicator_of_mem (hSU hw)]
  linarith [hA w hw]

theorem whole_neg {z : ℂ} {r : ℝ} (hr : 0 < r) (hd : Disjoint (Metric.ball z r) (Metric.sphere 0 1)) {q : ℝ} (hq : 0 < q) :
    ∫⁻ h, Fq z r h ^ (-q) ∂wholePlaneLaw < ⊤ := by
  have hP := P52.wholePlane_probability
  have hBK : Metric.closedBall z (r / 2) ⊆ (ballW z r : Set ℂ) := Metric.closedBall_subset_ball (by linarith)
  obtain ⟨hh', hz, hdec, hharm, -, hzb, a₀, a₁, ha₁, htail⟩ :=
    LQGMetric.DG.L22.dg_lemma22 (U := ballW z r) P40.wholePlaneLaw_normalized hd Metric.isBounded_ball (isCompact_closedBall z (r / 2)) hBK
  have hzb' : GFF wholePlaneLaw (fun ω => LQGMetric.restrictTo (ballW z r) (hz ω)) (fun _ => 0) := gff_iff_zb.2 ⟨hP, hzb⟩
  refine neg_of_tail (Y := fun h => criticalChaos (LQGMetric.restrictTo (ballW z r) (hz h)) (Metric.ball z (r / 2)))
    (((Measure.measurable_coe measurableSet_ball).comp (P53.measurable_criticalChaos _)).comp hzb.measurable) ha₁ hq htail ?_
    (P36.mass_negative_moment hr (by linarith) hzb')
  filter_upwards [hharm] with h ⟨g, hg, hrep⟩ A hA
  have hgc : ContinuousOn g (points (ballW z r)) := fun w hw => (hg w hw).1.continuousAt.continuousWithinAt
  have h1 : restrictField (ballW z r) h = LQGMetric.restrictTo (ballW z r) (hz h) + regular (ballW z r) g := by
    rw [P356.restrictTo_eq]
    refine fext fun φ => ?_
    rw [add_app, reg_apply (loc_cont hgc), ← hrep φ]
    have h2 : h = hh' h + hz h := hdec h
    conv_lhs => rw [h2]
    exact add_comm _ _
  rw [Fq, h1]
  refine weyl_ge _ hgc measurableSet_ball (Metric.ball_subset_closedBall.trans hBK) fun w hw => ?_
  by_contra hc
  exact hA ⟨g, hg, hrep, w, Metric.ball_subset_closedBall hw, lt_of_lt_of_le (not_le.1 hc |> lt_neg_of_lt_neg) (neg_le_abs _)⟩

end CriticalFK.P619
