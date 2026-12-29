import CriticalFK.P61BoundarySubsequence
import CriticalFK.P61BoundaryMarkov
import CriticalFK.P61BoundaryWeights
import CriticalFK.P62BoundarySequence

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P61.Boundary
open S32 MoT MoT.Anc MoT.S03A2 MoT.S03A1B

lemma near_exponent (k : ℕ) : criticalExponent * nearParameter k = S01.nearParameter k := by
  unfold nearParameter
  field_simp [criticalExponent_pos.ne']

lemma normalized_restriction {z r c s α : ℝ}
    (hle : halfBallW c s ≤ halfBallW z r) (hI : edgeInterval c s ⊆ edgeInterval z r)
    {h : Fld (S01.diskWindow z r)} {g : Fld (S01.diskWindow c s)} {w : ℂ → ℝ}
    (hp : EdgeEvent (criticalExponent * α) (edgeInterval z r) (S03F1.evenFld (halfBallW z r) h))
    (hg : EdgeEvent (criticalExponent * α) (edgeInterval c s) (S03F1.evenFld (halfBallW c s) g))
    (hw : ContinuousOn w (points (halfBallW c s) ∪ onLine (edgeInterval c s)))
    (he : restrictField (halfBallW c s) (S03F1.evenFld (halfBallW z r) h) =
      S03F1.evenFld (halfBallW c s) g + regular (halfBallW c s) w) :
    (normalizedChaos α z r h).restrict (edgeInterval c s) =
      (normalizedChaos α c s g).withDensity (fun x => ENNReal.ofReal (Real.exp (criticalExponent * α / 2 * w x))) := by
  have H := (edge_loc hle (S03A9A.flat_half c s) hI hp).2
  rw [he, (edge_weyl (S03A9A.flat_half c s) hg hw).2] at H
  simp only [normalizedChaos, rawChaos, Measure.restrict_smul, withDensity_smul_measure]
  exact congrArg (fun μ : Measure ℝ => (ENNReal.ofReal (2*(criticalExponent-α)))⁻¹ • μ) H.symm

/-- Independent inner fields, with the random harmonic addition passed through
one common deterministic near-critical subsequence. -/
theorem localComparison (hE : E4_NearCritical) : F2_LocalComparison := by
  intro z r hr m c s hs hd
  obtain ⟨g, w, hgl, hind, hw, hsplit⟩ := independent_edge_parts c s hs hd
  refine ⟨g, hgl, hind, ?_⟩
  letI := diskLaw_probability z r
  obtain ⟨a, ha, hga⟩ := disk_family_subsequence hE c s (fun i => (hs i).1)
    g (fun i => (hgl i).1) (fun i => (hgl i).2) id strictMono_id
  obtain ⟨b, hb, hparent⟩ := disk_family_subsequence hE (ι := Unit)
    (fun _ => z) (fun _ => r) (fun _ => hr) (fun _ => id)
    (fun _ => measurable_id) (fun _ => Measure.map_id) a ha
  have hgood : ∀ᵐ h ∂S01.diskLaw z r, ∀ i k,
      EdgeEvent (S01.nearParameter k) (edgeInterval (c i) (s i))
        (S03F1.evenFld (halfBallW (c i) (s i)) (g i h)) := by
    apply ae_all_iff.mpr
    intro i
    have H := P62.Boundary.disk_edge (z := c i) (r := s i) P62.nearParameter_mem
    rw [← (hgl i).2] at H
    exact ae_of_ae_map (hgl i).1.aemeasurable H
  have ht : Tendsto (fun n => criticalExponent * nearParameter (a (b n)) / 2) atTop (𝓝 1) := by
    simp only [near_exponent]
    simpa using ((tendsto_nhds_of_tendsto_nhdsWithin P62.nearParameter_tendsto).comp
      (ha.comp hb).tendsto_atTop).div_const 2
  filter_upwards [hga, hparent, hgood,
    P62.Boundary.disk_edge (z := z) (r := r) P62.nearParameter_mem, hsplit]
    with h hga hp hg hpg he i hpos
  have hsub := complex_closedBall_subset (hs i).1 (hs i).2
  have hle : halfBallW (c i) (s i) ≤ halfBallW z r :=
    fun x hx => ⟨hsub (Metric.ball_subset_closedBall hx.1), hx.2⟩
  have hI : edgeInterval (c i) (s i) ⊆ edgeInterval z r := by
    rw [edgeInterval_eq_ball]
    exact Metric.ball_subset_closedBall.trans (hs i).2
  have hwR : ContinuousOn (fun x : ℝ => w i h x) (edgeInterval (c i) (s i)) :=
    (hw i h).comp Complex.continuous_ofReal.continuousOn (fun x hx => Or.inr ⟨x, hx, rfl⟩)
  have H₁ := P62.Boundary.vague_restrict_source.mpr ((hp ()).restrict isOpen_Ioo hI)
  have H₂ := vague_exp isOpen_Ioo (vague_subseq (hga i) hb)
    (fun n => normalized_local (nearParameter_mem _).2 _ _ _) hwR ht
  simp only [one_mul] at H₂
  have hseq : ∀ n, (normalizedChaos (nearParameter (a (b n))) z r h).restrict (edgeInterval (c i) (s i)) =
      (normalizedChaos (nearParameter (a (b n))) (c i) (s i) (g i h)).withDensity
        (fun x => ENNReal.ofReal (Real.exp (criticalExponent * nearParameter (a (b n)) / 2 * w i h x))) := by
    intro n
    apply normalized_restriction hle hI _ _ (hw i h) (he i)
    · simpa only [near_exponent] using hpg (a (b n))
    · simpa only [near_exponent] using hg i (a (b n))
  change Vg (edgeInterval (c i) (s i))
    (fun n => (normalizedChaos (nearParameter (a (b n))) z r h).restrict (edgeInterval (c i) (s i)))
    ((diskChaos z r h).restrict (edgeInterval (c i) (s i))) at H₁
  simp only [hseq] at H₁
  have hmeasure := Vg.unique isOpen_Ioo H₁ H₂
  have hac : diskChaos (c i) (s i) (g i h) ≪
      (diskChaos (c i) (s i) (g i h)).withDensity (fun x => ENNReal.ofReal (Real.exp (w i h x))) :=
    withDensity_absolutelyContinuous'
      (local_aemeasurable isOpen_Ioo (hga i).1 hwR.rexp).ennreal_ofReal
      (ae_of_all _ fun x => (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')
  by_contra hn
  have hz : diskChaos z r h (edgeInterval (c i) (s i)) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hn)
  have hwz : ((diskChaos (c i) (s i) (g i h)).withDensity
      (fun x => ENNReal.ofReal (Real.exp (w i h x)))) (edgeInterval (c i) (s i)) = 0 := by
    rw [← hmeasure, Measure.restrict_apply (show MeasurableSet (edgeInterval (c i) (s i)) from measurableSet_Ioo), inter_self]
    exact hz
  exact hpos.ne' (measure_mono_null (S03A9A.half_sub (hs i).1) (hac hwz))

end CriticalFK.P61.Boundary
