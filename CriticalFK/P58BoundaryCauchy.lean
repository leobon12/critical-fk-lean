import CriticalFK.P58BoundarySHLimit

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P58.Boundary
open S32

/-- Fubini, the uniform diagonal bound, and the four far-pair limits. -/
theorem l2Cauchy_of_farLimits_domination (hF : S32.C1_FarLimits)
    (hD : S32.C3_Domination) : S32.C4_L2Cauchy := by
  intro z r K a ha b hb
  letI := diskLaw_probability z r
  letI : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using ha.2.1.measure_lt_top⟩
  letI : criticalFilter.IsCountablyGenerated := by unfold criticalFilter; infer_instance
  obtain ⟨H, ε, heps, hH⟩ := hD z r K a ha b hb
  refine ⟨ε, heps, ?_⟩
  intro n hn
  obtain ⟨hH0, iH, he0, he, hP⟩ := hH n hn
  have han : a ≤ n := by linarith [ha.2.2.2.1]
  have hn0 : 0 ≤ n := by linarith [ha.2.2.2.1]
  refine ⟨he0, ?_⟩
  intro f hf M hM hfM
  refine ⟨?_, ?_, ?_⟩
  · intro k hk T hT
    have hv := good_weighted_version ha hb.le han (by linarith : n ≤ T) hk hf hM hfM
    exact MemLp.ae_eq (ae_of_all _ (fun h => (mass_restrict hf (density b n k T) h).symm))
      (hv.integral_memLp (ν := volume.restrict K) 2)
  · intro ζ hζ
    have hh := comparison_eventual ha hb.le han hH0 iH he hP hf hM hfM
      (k := fun p : (ℝ × ℝ) × (ℝ × ℝ) => some p.1.1)
      (k' := fun p => some p.2.1) (T := fun p => p.1.2) (T' := fun p => p.2.2)
      (c := 1) (d := 1) (by norm_num) (by norm_num)
      (l := criticalFilter ×ˢ criticalFilter)
      (by
        filter_upwards [(critical_eventually (2 * n)).prod_mk (critical_eventually (2 * n))] with p hp
        exact ⟨(fun δ hδ => by cases hδ; exact hp.1.1),
          (fun δ hδ => by cases hδ; exact hp.2.1), hp.1.2, hp.2.2⟩)
      (fun x hx y hy hfar => critical_difference_tendsto hF ha hb han hf hM hfM hx hy hfar) hζ
    simpa only [one_mul, S32.Kernel.mass, S32.Kernel.density] using hh
  · intro ζ hζ
    have hh := comparison_eventual ha hb.le han hH0 iH he hP hf hM hfM
      (k := fun _ : ℝ × ℝ => none) (k' := fun _ => some 0)
      (T := fun p => p.1) (T' := fun p => p.2)
      (c := 1) (d := shCoefficient) (by norm_num) shCoefficient_mem (l := atTop ×ˢ atTop)
      (by
        filter_upwards [(eventually_ge_atTop (2 * n)).prod_mk (eventually_ge_atTop (2 * n))] with p hp
        exact ⟨(fun δ hδ => by cases hδ), (fun δ hδ => by cases hδ; exact ⟨le_rfl, gapMax_mem.1.le⟩), hp.1, hp.2⟩)
      (fun x hx y hy hfar => sh_difference_tendsto hF ha hb han hf hM hfM hx hy hfar) hζ
    simpa only [one_mul, S32.Kernel.mass, S32.Kernel.density, shCoefficient, one_div, div_eq_mul_inv, mul_comm] using hh

end CriticalFK.P58.Boundary
