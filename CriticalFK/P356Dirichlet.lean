import CriticalFK.S16StatementsReconstruction
import CriticalFK.P46VInputs
import CriticalFK.P52Weyl
import CriticalFK.P94Moments
import MoT.S03A9AD

/-! The critical mass of an inner disk for the zero-boundary field in the unit disk: a positive
fractional moment (Lemma 4.2) and all negative moments (two independent copies in two disks). -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open MoT.Anc (ballW)
open MoT.S03A9A (sim off)
open scoped ENNReal NNReal Classical
namespace CriticalFK.P356

theorem weyl' {U : Window} (h : Fld U) {g : ℂ → ℝ} (hg : ContinuousOn g (points U)) :
    S01.criticalChaos (h + regular U g) = (S01.criticalChaos h).withDensity
      (fun z => ENNReal.ofReal (Real.exp (2 * (points U).indicator g z))) := by
  have h1 : regular U g = regular U ((points U).indicator g) :=
    MoT.S03S2.reg_congr fun w hw => (indicator_of_mem hw g).symm
  rw [h1]
  refine P52.criticalChaos_weyl h ?_ (hg.congr fun w hw => indicator_of_mem hw g)
  rw [← piecewise_eq_indicator]
  exact hg.measurable_piecewise continuousOn_const U.isOpen.measurableSet

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

theorem gff_law {z : ℂ} {r : ℝ} {Z : Ω → Fld (ballW z r)} (hZ : GFF P Z fun _ => 0) :
    Measurable Z ∧ P.map Z = gffLaw (ballW z r) (fun _ => 0) := by
  have h := (MoT.S03S2.gff_iff_zb.1 hZ).2
  exact ⟨h.measurable, Lib.N25_2.map_eq_gffLaw_zero
    (LQGMetric.zbAdmissible_of_isBounded Metric.isBounded_ball) h⟩

theorem disk_facts {z : ℂ} {r : ℝ} (hr : 0 < r) :
    IsProbabilityMeasure (gffLaw (ballW z r) (fun _ => 0)) ∧
      S01.LocalAC (ballW z r) (gffLaw (ballW z r) (fun _ => 0)) :=
  ⟨P53.disk_probability z hr, P53.disk_localAC z hr⟩

theorem disk_pos {z : ℂ} {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (htr : t ≤ r)
    {Z : Ω → Fld (ballW z r)} (hZ : GFF P Z fun _ => 0) :
    ∀ᵐ ω ∂P, S01.criticalChaos (Z ω) (Metric.ball z t) ≠ 0 := by
  obtain ⟨hm, hl⟩ := gff_law hZ
  obtain ⟨hp, hac⟩ := disk_facts (z := z) hr
  have h := (P46.compact_chart_local_limits _ _ hp hac).1.2.1
  rw [← hl] at h
  filter_upwards [ae_of_ae_map hm.aemeasurable h] with ω h
  exact (h.2.2 _ Metric.isOpen_ball (Metric.ball_subset_ball htr)
    ⟨z, Metric.mem_ball_self ht⟩).ne'

theorem sim_measurable (z ζ : ℂ) (r s : ℝ) : Measurable (sim z ζ r s) := by
  unfold sim; fun_prop

/-- The mass of the copy in the small disk. -/
theorem copy_mass {ζ : ℂ} {s : ℝ} (hs : 0 < s) {Z' : Ω → Fld (ballW ζ s)}
    (hZ : GFF P Z' fun _ => 0) : ∀ᵐ ω ∂P,
      ENNReal.ofReal (Real.exp (4 * Real.log s)) *
        S01.criticalChaos (MoT.S03F1.comp (ballW 0 1) (sim 0 ζ 1 s) (Z' ω)) (Metric.ball 0 (1/4))
        = S01.criticalChaos (Z' ω) (Metric.ball ζ (s / 4)) := by
  obtain ⟨hm, hl⟩ := gff_law hZ
  obtain ⟨hp, hac⟩ := disk_facts (z := ζ) hs
  have hc := MoT.S03A9A.sim_conf (z := 0) (ζ := ζ) one_pos hs
  have ho : MoT.ConfOnto (sim 0 ζ 1 s) (ballW 0 1) (ballW ζ s) :=
    ⟨hc.diff, hc.maps, hc.inj, (MoT.S03A9A.sim_onto one_pos hs).ge⟩
  have h := P53.E2_2_of P46.compact_chart_local_limits _ _ _ hp hac _ ho
  rw [← hl] at h
  filter_upwards [ae_of_ae_map hm.aemeasurable h] with ω h
  rw [← h, Measure.map_apply (sim_measurable _ _ _ _) measurableSet_ball,
    MoT.S03A9A.comp_eq 2 one_pos hs hc, weyl' _ continuousOn_const,
    show sim 0 ζ 1 s ⁻¹' Metric.ball ζ (s / 4) = Metric.ball 0 (1 / 4) from ?_]
  · have hq : MoT.Q 2 = 2 := by norm_num [MoT.Q, QuantumZipper.Qc]
    have hsub : Metric.ball (0 : ℂ) (1/4) ⊆ points (ballW 0 1) :=
      Metric.ball_subset_ball (by norm_num)
    rw [withDensity_apply _ measurableSet_ball, setLIntegral_congr_fun measurableSet_ball
      (g := fun _ => ENNReal.ofReal (Real.exp (-(4 * Real.log s)))) (fun w hw => ?_),
      setLIntegral_const, mul_comm (ENNReal.ofReal (Real.exp (-(4 * Real.log s)))) _,
      mul_left_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, ENNReal.ofReal_one, mul_one]
    simp only [indicator_of_mem (hsub hw), hq, div_one]
    congr 2; ring
  · ext w
    have := MoT.S03A9A.sim_mem (z := 0) (ζ := ζ) (t := 1 / 4) one_pos hs w
    rw [one_mul, show s * (1 / 4) = s / 4 by ring] at this
    exact this

/-- **All negative moments of the critical mass**, zero-boundary field. -/
theorem dirichlet_neg {p : ℝ} (hp : 0 < p) :
    ∫⁻ h, S01.criticalChaos h (Metric.ball (0 : ℂ) (1/4)) ^ (-p)
      ∂gffLaw (ballW 0 1) (fun _ => 0) < ⊤ := by
  have hZ : GFF (gffLaw (ballW 0 1) (fun _ => 0)) (id : Fld (ballW 0 1) → _) (fun _ => 0) :=
    Lib.N25_2.gff_gffLaw (LQGMetric.zbAdmissible_of_isBounded Metric.isBounded_ball)
      locallyIntegrableOn_zero
  let ζ : Fin 2 → ℂ := fun i => 0 + (((1 / 2 : ℝ) * off i : ℝ) : ℂ)
  obtain ⟨hζ, hd⟩ := MoT.S03A9A.geom (z := 0) (r := 1 / 2) (by norm_num) (ζ := ζ) fun _ => rfl
  have hs : (0 : ℝ) < 1 / 2 / 8 := by norm_num
  have hle : ∀ i, ballW (ζ i) (1 / 2 / 8) ≤ ballW 0 1 := fun i =>
    Metric.ball_subset_ball' (by rw [hζ]; norm_num)
  refine MoT.S03A9A.neg_of_low (lam := 2) one_pos hs hle hd
    (F := fun T => S01.criticalChaos T (Metric.ball 0 (1/4)))
    ((Measure.measurable_coe measurableSet_ball).comp (P53.measurable_criticalChaos _)) hp
    (Real.exp_pos (4 * Real.log (1 / 2 / 8)))
    (fun Ω _ P Z h => disk_pos one_pos (by norm_num) (by norm_num) h)
    (fun i Ω _ P Z Z' h h' => ?_) hZ
  obtain ⟨hm, hl⟩ := gff_law h
  obtain ⟨hpr, hac⟩ := disk_facts (z := 0) one_pos
  have hr := ((P46.compact_chart_local_limits _ _ hpr hac).2.1 _ (hle i)).2
  rw [← hl] at hr
  filter_upwards [ae_of_ae_map hm.aemeasurable hr, copy_mass hs h'] with ω h1 h2 g M hg he hM
  have hb : Metric.ball (ζ i) (1 / 2 / 8 / 4) ⊆ Metric.ball (ζ i) (1 / 2 / 8) :=
    Metric.ball_subset_ball (by norm_num)
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm (ENNReal.ofReal _), mul_assoc, h2]
  calc _ ≤ S01.criticalChaos (Z' ω + regular (ballW (ζ i) (1 / 2 / 8)) g)
        (Metric.ball (ζ i) (1 / 2 / 8 / 4)) := by
        rw [weyl' _ hg]
        refine MoT.S03A9A.dens_ge measurableSet_ball fun w hw =>
          ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
        rw [indicator_of_mem (show w ∈ points (ballW (ζ i) (1 / 2 / 8)) from hb hw)]
        have h3 := hM w (Metric.ball_subset_closedBall
          (Metric.ball_subset_ball (by norm_num) hw))
        have := neg_abs_le (g w)
        linarith
    _ = S01.criticalChaos (Z ω) (Metric.ball (ζ i) (1 / 2 / 8 / 4)) := by
        rw [← he, h1, Measure.restrict_apply measurableSet_ball]
        exact congrArg _ (inter_eq_left.2 hb)
    _ ≤ _ := measure_mono (Metric.ball_subset_ball' (by rw [hζ]; norm_num))

/-- **A positive fractional moment**, zero-boundary field. -/
theorem dirichlet_pos : ∃ p : ℝ, 0 < p ∧
    ∫⁻ h, S01.criticalChaos h (Metric.ball (0 : ℂ) (1/4)) ^ p
      ∂gffLaw (ballW 0 1) (fun _ => 0) < ⊤ := by
  obtain ⟨p, hp, h⟩ := P94.L4_2_critical_mass_of 0 (1 / 4) 1 (by norm_num) (by norm_num)
  have h0 : 0 < p := by linarith [hp.1]
  exact ⟨p, h0, lt_of_le_of_lt (lintegral_mono fun g => ENNReal.rpow_le_rpow
    (measure_mono Metric.ball_subset_closedBall) h0.le) h⟩

end CriticalFK.P356
