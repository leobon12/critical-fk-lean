import CriticalFK.P61BoundaryScalingKernel

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P61.Boundary
open S32 MoT MoT.Anc MoT.S03A2 MoT.S03S2 MoT.S03A9A

/-- The radius-normalized critical line measure scales by the square. -/
theorem scaling (hE : E4_NearCritical) : F2_Scaling := by
  intro z r hr
  let P := S01.diskLaw (0:ℝ) 1
  let g : Fld (S01.diskWindow (0:ℝ) 1) → Fld (S01.diskWindow z r) :=
    S03F1.comp (S01.diskWindow z r) (sim z (0:ℝ) r 1)
  letI := diskLaw_probability 0 1
  have hG : GFF P (id : Fld (S01.diskWindow (0:ℝ) 1) → _) (fun _ => 0) :=
    Lib.N25_2.gff_gffLaw (LQGMetric.zbAdmissible_of_isBounded Metric.isBounded_ball)
      locallyIntegrableOn_zero
  have hg : GFF P g (fun _ => 0) := comp_zb (sim_conf hr zero_lt_one)
    (by
      change sim z (0:ℝ) r 1 '' Metric.ball (z:ℂ) r = Metric.ball ((0:ℝ):ℂ) 1
      simpa only [mul_one] using
        sim_image (z := (z:ℂ)) (ζ := ((0:ℝ):ℂ)) (t := 1) hr zero_lt_one) hG
  have hgl : P.map g = S01.diskLaw z r := Lib.N25_2.map_eq_gffLaw_zero
    (LQGMetric.zbAdmissible_of_isBounded Metric.isBounded_ball) (gff_iff_zb.mp hg).2
  obtain ⟨a, ha, hga⟩ := disk_family_subsequence hE (ι := Unit)
    (fun _ => z) (fun _ => r) (fun _ => hr) (fun _ => g)
    (fun _ => hg.2.1) (fun _ => hgl) id strictMono_id
  obtain ⟨b, hb, hunit⟩ := disk_family_subsequence hE (ι := Unit)
    (fun _ => 0) (fun _ => 1) (fun _ => zero_lt_one) (fun _ => id)
    (fun _ => measurable_id) (fun _ => Measure.map_id) a ha
  have he : (fun h => diskChaos z r (g h) (edgeInterval z (r/2))) =ᵐ[P]
      (fun h => ENNReal.ofReal (r^2)*diskChaos 0 1 h (edgeInterval 0 (1/2))) := by
    filter_upwards [hga, hunit, disk_edge_good 0 1] with h hga hu hgood
    have Hd := vague_subseq (hga ()) hb
    have HM := vague_map isOpen_Ioo isOpen_Ioo (edgeAff_cont z r).measurable
      (edgeAff_cont z r).continuousOn (edgeInv_cont z r).continuousOn
      (edgeAff_maps z hr) (edgeInv_maps z hr)
      (fun x _ => edgeInv_aff z hr x) (fun x _ => edgeAff_inv z hr x)
      (fun n => (normalized_local (nearParameter_mem _).2 _ _ (g h)).1) Hd
    change Vg (edgeInterval 0 1)
      (fun n => (normalizedChaos (nearParameter (a (b n))) z r
        (S03F1.comp (S01.diskWindow z r) (sim z (0:ℝ) r 1) h)).map (edgeAff z r))
      ((diskChaos z r (g h)).map (edgeAff z r)) at HM
    simp only [normalized_aff (nearParameter_mem _) z hr (hgood _)] at HM
    have HU := vague_smul_limit (hu ()) (fun n => (Real.exp_pos _).le)
      (by positivity : 0 ≤ r^2) (affine_coefficient_tendsto hr (ha.comp hb))
    have H := congrArg (fun μ : Measure ℝ => μ (edgeInterval 0 (1/2))) (Vg.unique isOpen_Ioo HM HU)
    rw [Measure.map_apply (edgeAff_cont z r).measurable
      (show MeasurableSet (edgeInterval 0 (1/2)) from measurableSet_Ioo),
      Measure.smul_apply, smul_eq_mul] at H
    have hp : edgeAff z r ⁻¹' edgeInterval 0 (1/2) = edgeInterval z (r/2) := by
      ext x
      simp only [mem_preimage, edgeInterval, mem_Ioo, edgeAff, zero_add, zero_sub, one_div]
      rw [← div_eq_inv_mul, lt_div_iff₀ hr, div_lt_iff₀ hr]
      constructor <;> intro hx <;> constructor <;> linarith [hx.1, hx.2]
    rwa [hp] at H
  rw [← hgl, Measure.map_map (diskChaos_eval_measurable z r
    (show MeasurableSet (edgeInterval z (r/2)) from measurableSet_Ioo)) hg.2.1]
  exact Measure.map_congr he

end CriticalFK.P61.Boundary
