import CriticalFK.P61ScalingKernel

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P61
open S01 S31 MoT MoT.S03A2 MoT.S03S2 MoT.S03A10A

/-- The law of the radius-normalized critical area scales by the fourth power. -/
theorem F2_Scaling_from_inputs (hE : CriticalFK.S31.E4_NearCritical) :
    CriticalFK.S31.F2_Scaling := by
  intro z r hr
  let P := diskLaw 0 1
  let g : Fld (diskWindow 0 1) → Fld (diskWindow z r) :=
    S03F1.comp (diskWindow z r) (aff z r)
  letI := diskLaw_probability 0 1
  have hG : GFF P (id : Fld (diskWindow 0 1) → _) (fun _ => 0) :=
    Lib.N25_2.gff_gffLaw (LQGMetric.zbAdmissible_of_isBounded Metric.isBounded_ball)
      locallyIntegrableOn_zero
  have hg : GFF P g (fun _ => 0) := comp_zb (aff_onto z hr).conf
    (aff_onto z hr).2.image_eq hG
  have hgl : P.map g = diskLaw z r := Lib.N25_2.map_eq_gffLaw_zero
    (LQGMetric.zbAdmissible_of_isBounded Metric.isBounded_ball) (gff_iff_zb.mp hg).2
  obtain ⟨a, ha, hga⟩ := disk_family_subsequence hE (ι := Unit)
    (fun _ => z) (fun _ => r) (fun _ => hr) (fun _ => g)
    (fun _ => hg.2.1) (fun _ => hgl) id strictMono_id
  obtain ⟨b, hb, hunit⟩ := disk_family_subsequence hE (ι := Unit)
    (fun _ => 0) (fun _ => 1) (fun _ => zero_lt_one) (fun _ => id)
    (fun _ => measurable_id) (fun _ => Measure.map_id) a ha
  have he : (fun h => diskChaos z r (g h) (Metric.ball z (r/2))) =ᵐ[P]
      (fun h => ENNReal.ofReal (r^4) * diskChaos 0 1 h (Metric.ball 0 (1/2))) := by
    filter_upwards [hga, hunit, disk_chart_good 0 1] with h hga hu hgood
    have Hd := P62.chaos_subseq (hga ()) hb
    have HM := P53.vague_map_conf (aff_onto z hr)
      (fun n => (P62.normalized_local (P62.nearParameter_mem _).2 (g h)).1)
      ((P62.chaos_vg_iff _ _ _).mp Hd)
    dsimp only [g] at HM
    simp only [normalized_aff (P62.nearParameter_mem _) z hr (hgood _)] at HM
    have HU := vague_smul_limit ((P62.chaos_vg_iff _ _ _).mp (hu ()))
      (fun n => (Real.exp_pos _).le) (by positivity : 0 ≤ r^4)
      (affine_coefficient_tendsto hr (ha.comp hb))
    have H := congrArg (fun μ : Measure ℂ => μ (Metric.ball 0 (1/2)))
      (Vg.unique (diskWindow 0 1).isOpen HM HU)
    rw [Measure.map_apply (aff_measurable z r) Metric.isOpen_ball.measurableSet,
      Measure.smul_apply, smul_eq_mul] at H
    have hp : aff z r ⁻¹' Metric.ball 0 (1/2) = Metric.ball z (r/2) := by
      ext x
      simp only [mem_preimage, Metric.mem_ball, dist_eq_norm, sub_zero, norm_aff z hr,
        inv_mul_lt_iff₀ hr, mul_one_div]
    rwa [hp] at H
  rw [← hgl, Measure.map_map (diskChaos_eval_measurable z r Metric.isOpen_ball.measurableSet) hg.2.1]
  exact Measure.map_congr he

end CriticalFK.P61
