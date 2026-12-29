import CriticalFK.P61Subsequence
import CriticalFK.P61Markov
import CriticalFK.P62Transfer

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P61
open S01 S31 MoT.S03A2

/-- Independence belongs to the inner Dirichlet fields. The random harmonic
addition is handled sample by sample on a common subsequence. -/
theorem F2_LocalComparison_from_inputs (hE : CriticalFK.S31.E4_NearCritical) :
    CriticalFK.S31.F2_LocalComparison := by
  intro z r hr m c s hs hd
  obtain ⟨g, w, hgl, hind, hw, hsplit⟩ := independent_disk_parts c s hs hd
  refine ⟨g, hgl, hind, ?_⟩
  letI := diskLaw_probability z r
  obtain ⟨a, ha, hga⟩ := disk_family_subsequence hE c s (fun i => (hs i).1)
    g (fun i => (hgl i).1) (fun i => (hgl i).2) id strictMono_id
  obtain ⟨b, hb, hparent⟩ := disk_family_subsequence hE (ι := Unit)
    (fun _ => z) (fun _ => r) (fun _ => hr) (fun _ => id)
    (fun _ => measurable_id) (fun _ => Measure.map_id) a ha
  have hgood : ∀ᵐ h ∂diskLaw z r, ∀ i k, AreaGood (nearParameter k) (g i h) := by
    apply ae_all_iff.mpr
    intro i
    apply ae_of_ae_map (μ := diskLaw z r)
      (p := fun h => ∀ k, AreaGood (nearParameter k) h) (hgl i).1.aemeasurable
    rw [(hgl i).2]
    exact P62.disk_area_good _ _
  filter_upwards [hga, hparent, hgood, P62.disk_area_good z r, hsplit]
    with h hga hp hg hpg he i hpos
  have hsub : diskWindow (c i) (s i) ≤ diskWindow z r :=
    Metric.ball_subset_closedBall.trans (hs i).2
  have H₁ := P62.chaos_restrict hsub (hp ()) hpg
  have H₂ := P62.chaos_add (ha.comp hb) (P62.chaos_subseq (hga i) hb) (hg i) (hw i h)
  rw [← he i] at H₂
  have hmeasure := Vg.unique (diskWindow (c i) (s i)).isOpen
    ((P62.chaos_vg_iff _ _ _).mp H₁) ((P62.chaos_vg_iff _ _ _).mp H₂)
  have hac : diskChaos (c i) (s i) (g i h) ≪
      (diskChaos (c i) (s i) (g i h)).withDensity
        (fun x => ENNReal.ofReal (Real.exp (2 * w i h x))) :=
    withDensity_absolutelyContinuous'
      (P62.local_aemeasurable (hga i).1.1
        ((continuousOn_const.mul (hw i h)).rexp)).ennreal_ofReal
      (ae_of_all _ fun x => (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')
  by_contra hn
  have hz : diskChaos z r h (Metric.ball (c i) (s i)) = 0 :=
    nonpos_iff_eq_zero.mp (not_lt.mp hn)
  have hwz : ((diskChaos (c i) (s i) (g i h)).withDensity
      (fun x => ENNReal.ofReal (Real.exp (2 * w i h x)))) (Metric.ball (c i) (s i)) = 0 := by
    rw [← hmeasure, Measure.restrict_apply Metric.isOpen_ball.measurableSet]
    change diskChaos z r h (Metric.ball (c i) (s i) ∩ Metric.ball (c i) (s i)) = 0
    rw [inter_self]
    exact hz
  exact hpos.ne' (measure_mono_null (Metric.ball_subset_ball (by linarith [(hs i).1])) (hac hwz))

end CriticalFK.P61
