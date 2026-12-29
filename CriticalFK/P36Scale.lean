import CriticalFK.P36Measure
import MoT.S03A9AD
import MoT.S03A10AH

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Real Classical
namespace CriticalFK.P36
open S01 MoT.Anc MoT.S03S2 MoT.S03A9A

theorem Q_two : MoT.Q 2 = 2 := by norm_num [MoT.Q, QuantumZipper.Qc]

theorem sim_mass {z ζ : ℂ} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    {T : Fld (ballW ζ s)} (H : Good T)
    (Hc : Good (MoT.S03F1.comp (ballW z r) (sim z ζ r s) T)) :
    criticalChaos (MoT.S03F1.comp (ballW z r) (sim z ζ r s) T)
        (Metric.ball z (r / 2)) =
      ENNReal.ofReal (Real.exp (-(4 * Real.log (s / r)))) *
        criticalChaos T (Metric.ball ζ (s / 2)) := by
  have hf := sim_conf (z := z) (ζ := ζ) hr hs
  have honto : MoT.ConfOnto (sim z ζ r s) (ballW z r) (ballW ζ s) :=
    ⟨hf.diff, hf.maps, hf.inj, (sim_onto hr hs).symm.subset⟩
  have hc : MoT.chg 2 (ballW z r) (sim z ζ r s) T =
      MoT.S03F1.comp (ballW z r) (sim z ζ r s) T +
        regular (ballW z r) (fun _ => 2 * Real.log (s / r)) := by
    rw [chg_eq 2 hf]
    congr 1
    exact reg_congr fun x _ => by rw [corr_sim 2 hr hs, Q_two]
  have H' : Good (MoT.chg 2 (ballW z r) (sim z ζ r s) T) := by
    rw [hc]
    exact P47.criticalGood_add Hc continuousOn_const
  have he := P53.criticalChaos_conf_of_limits honto H.1 H'.1 H.2.2 H'.2.2
  have hm : Measurable (sim z ζ r s) :=
    (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))).measurable
  have hp : sim z ζ r s ⁻¹' Metric.ball ζ (s / 2) = Metric.ball z (r / 2) := by
    ext x
    simpa only [mem_preimage, mul_one_div] using (sim_mem (t := 1 / 2) hr hs x)
  have hb := congrArg (fun μ : Measure ℂ => μ (Metric.ball ζ (s / 2))) he
  rw [Measure.map_apply hm Metric.isOpen_ball.measurableSet, hp] at hb
  rw [comp_eq 2 hr hs hf, area_add H' continuousOn_const,
    withDensity_const, Measure.smul_apply, smul_eq_mul, hb, Q_two]
  have he2 : (2 : ℝ) * -(2 * Real.log (s / r)) = -(4 * Real.log (s / r)) := by ring
  rw [he2]

theorem low_area {z ζ : ℂ} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hle : ballW ζ s ≤ ballW z r)
    (hhalf : Metric.ball ζ (s / 2) ⊆ Metric.ball z (r / 2))
    {T : Fld (ballW z r)} {T' : Fld (ballW ζ s)} (hT : Good T) (hT' : Good T')
    (hc : Good (MoT.S03F1.comp (ballW z r) (sim z ζ r s) T'))
    {g : ℂ → ℝ} {M : ℝ} (hg : ContinuousOn g (Metric.ball ζ s))
    (he : restrictField (ballW ζ s) T = T' + regular (ballW ζ s) g)
    (hM : ∀ w ∈ Metric.closedBall ζ (s / 2), |g w| ≤ M) :
    ENNReal.ofReal (Real.exp (4 * Real.log (s / r)) * Real.exp (-2 * M)) *
      criticalChaos (MoT.S03F1.comp (ballW z r) (sim z ζ r s) T')
        (Metric.ball z (r / 2)) ≤ criticalChaos T (Metric.ball z (r / 2)) := by
  have hz : Metric.ball ζ (s / 2) ⊆ points (ballW ζ s) :=
    Metric.ball_subset_ball (by linarith)
  have e2 : criticalChaos T (Metric.ball ζ (s / 2)) =
      criticalChaos (T' + regular (ballW ζ s) g) (Metric.ball ζ (s / 2)) := by
    rw [← area_restr hle hT hz Metric.isOpen_ball.measurableSet, he]
  refine le_trans ?_ (measure_mono hhalf)
  rw [sim_mass hr hs hT' hc, e2, area_add hT' hg, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), mul_right_comm, ← Real.exp_add,
    add_neg_cancel, Real.exp_zero, one_mul]
  refine dens_ge Metric.isOpen_ball.measurableSet fun w hw =>
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  linarith [neg_abs_le (g w), hM w (Metric.ball_subset_closedBall hw)]

theorem mass_negative_moment {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {z : ℂ} {r p : ℝ} (hr : 0 < r) (hp : 0 < p)
    {Z : Ω → Fld (ballW z r)} (hZ : GFF P Z (fun _ => 0)) :
    ∫⁻ ω, criticalChaos (Z ω) (Metric.ball z (r / 2)) ^ (-p) ∂P < ⊤ := by
  have hs : 0 < r / 8 := by positivity
  let ζ : Fin 2 → ℂ := fun i => z + ((r * off i : ℝ) : ℂ)
  obtain ⟨hζ, hd⟩ := geom hr (ζ := ζ) fun _ => rfl
  have hle : ∀ i, ballW (ζ i) (r / 8) ≤ ballW z r :=
    fun i => Metric.ball_subset_ball' (by rw [hζ]; linarith)
  refine neg_of_low (lam := 2) hr hs hle hd
    (F := fun T => criticalChaos T (Metric.ball z (r / 2)))
    ((Measure.measurable_coe Metric.isOpen_ball.measurableSet).comp
      (P47.measurable_criticalChaos _)) hp (Real.exp_pos (4 * Real.log (r / 8 / r)))
    (fun Ω _ P Z h => pos_zb hr h) (fun i Ω _ P Z Z' h h' => ?_) hZ
  have hc := comp_zb (sim_conf (z := z) (ζ := ζ i) hr hs) (sim_onto hr hs) h'
  filter_upwards [good_zb h, good_zb h', good_zb hc] with ω h1 h2 h3 g M hg he hM
  exact low_area hr hs (hle i) (Metric.ball_subset_ball' (by rw [hζ]; linarith))
    h1 h2 h3 hg he hM

end CriticalFK.P36
