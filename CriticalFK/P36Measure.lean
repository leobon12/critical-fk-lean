import CriticalFK.P94Convergence
import CriticalFK.P47LocalConvergence
import CriticalFK.P53Covariance
import MoT.S03A10AF

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Real Classical
namespace CriticalFK.P36
open S01 MoT.Anc MoT.S03S2

abbrev Good {U : Window} (h : Fld U) := P47.CriticalGood h

theorem good_zb {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {z : ℂ} {r : ℝ} {Z : Ω → Fld (ballW z r)}
    (hZ : GFF P Z (fun _ => 0)) : ∀ᵐ ω ∂P, Good (Z ω) :=
  P47.criticalGood_gff P94.E2_1_proved hZ

theorem good_loc {U : Window} {P : Measure (Fld U)} (H : LocGFF U P) :
    ∀ᵐ h ∂P, Good h := P47.criticalGood_locGFF P94.E2_1_proved H

theorem area_add {U : Window} {h : Fld U} (H : Good h)
    {u : ℂ → ℝ} (hu : ContinuousOn u (points U)) :
    criticalChaos (h + regular U u) =
      (criticalChaos h).withDensity (fun z => ENNReal.ofReal (Real.exp (2 * u z))) :=
  P47.criticalChaos_eq (P47.sequenceLimit_add H.1 H.2.2 hu)

theorem area_restr {U V : Window} (hV : V ≤ U) {h : Fld U} (H : Good h)
    {B : Set ℂ} (hB : B ⊆ points V) (hm : MeasurableSet B) :
    criticalChaos (restrictField V h) B = criticalChaos h B := by
  rw [P47.criticalChaos_restrict hV H, Measure.restrict_apply hm,
    inter_eq_left.mpr hB]

theorem fin_ball {V : Window} {w : ℂ} {ε : ℝ} {h : Fld V}
    (hB : Metric.closedBall w ε ⊆ points V) :
    criticalChaos h (Metric.ball w ε) ≠ ⊤ :=
  ((measure_mono Metric.ball_subset_closedBall).trans_lt
    ((P47.criticalChaos_local h).2 _ (isCompact_closedBall _ _) hB)).ne

theorem pos_ball {V : Window} {w : ℂ} {ε : ℝ} {h : Fld V} (H : Good h)
    (hε : 0 < ε) (hB : Metric.ball w ε ⊆ points V) :
    criticalChaos h (Metric.ball w ε) ≠ 0 :=
  (H.2.1.2.2 _ Metric.isOpen_ball hB ⟨w, Metric.mem_ball_self hε⟩).ne'

theorem pos_zb {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {z : ℂ} {r : ℝ} (hr : 0 < r) {Z : Ω → Fld (ballW z r)}
    (hZ : GFF P Z (fun _ => 0)) :
    ∀ᵐ ω ∂P, criticalChaos (Z ω) (Metric.ball z (r / 2)) ≠ 0 :=
  (good_zb hZ).mono fun _ H => pos_ball H (by positivity)
    (Metric.ball_subset_ball (by linarith))

def lg (ε : ℝ) {U : Window} (h : Fld U) (w : ℂ) : ℝ :=
  (2 : ℝ)⁻¹ * Real.log (criticalChaos h (Metric.ball w ε)).toReal

theorem meas_lg (ε : ℝ) {U : Window} (w : ℂ) :
    Measurable (fun h : Fld U => lg ε h w) :=
  (((Measure.measurable_coe Metric.isOpen_ball.measurableSet).comp
    (P47.measurable_criticalChaos U)).ennreal_toReal.log).const_mul _

theorem lg_add {U V : Window} (hV : V ≤ U) {h : Fld U} {T : Fld V}
    {u : ℂ → ℝ} (hu : ContinuousOn u (points V))
    (he : restrictField V h = T + regular V u) (Gh : Good h) (GT : Good T)
    {w : ℂ} {ε t : ℝ} (hB : Metric.closedBall w ε ⊆ points V)
    (h0 : criticalChaos h (Metric.ball w ε) ≠ 0 ∨ criticalChaos T (Metric.ball w ε) ≠ 0)
    (ht : ∀ x ∈ Metric.ball w ε, |u x - u w| ≤ t) :
    criticalChaos h (Metric.ball w ε) ≠ 0 ∧ criticalChaos T (Metric.ball w ε) ≠ 0 ∧
      |lg ε h w - lg ε T w - u w| ≤ t := by
  have hBV := Metric.ball_subset_closedBall.trans hB
  have hm : MeasurableSet (Metric.ball w ε) := Metric.isOpen_ball.measurableSet
  have e : criticalChaos h (Metric.ball w ε) =
      ∫⁻ x in Metric.ball w ε, ENNReal.ofReal (Real.exp (2 * u x)) ∂criticalChaos T := by
    rw [← area_restr hV Gh hBV hm, he, area_add GT hu, withDensity_apply _ hm]
  have h1 : criticalChaos h (Metric.ball w ε) ≤
      ENNReal.ofReal (Real.exp (2 * (u w + t))) * criticalChaos T (Metric.ball w ε) := by
    rw [e, ← setLIntegral_const]
    exact setLIntegral_mono' hm fun x hx => ENNReal.ofReal_le_ofReal
      (Real.exp_le_exp.2 (by linarith [(abs_le.1 (ht x hx)).2]))
  have h2 : ENNReal.ofReal (Real.exp (2 * (u w - t))) * criticalChaos T (Metric.ball w ε) ≤
      criticalChaos h (Metric.ball w ε) := by
    rw [e, ← setLIntegral_const]
    exact setLIntegral_mono' hm fun x hx => ENNReal.ofReal_le_ofReal
      (Real.exp_le_exp.2 (by linarith [(abs_le.1 (ht x hx)).1]))
  obtain ⟨a1, a2, a3, a4⟩ := MoT.S03A10A.log_cmp (fin_ball hB) h1 h2 h0
  refine ⟨a1, a2, ?_⟩
  unfold lg
  rw [abs_le]
  constructor <;> norm_num at * <;> linarith

end CriticalFK.P36
