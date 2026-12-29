import CriticalFK.P03SampledOverlap
import CriticalFK.P03TwoChartCompletion
import CriticalFK.P03SphereReconstruction

/-! The second regular chart completes the first one across its three marks.
This constructs a compact sphere metric before any choice of global version. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal
namespace CriticalFK.P03
open ST2 S02

theorem sampled_original_field (sp : State × (Fin 3 → Sphere)) :
    P46.sampledField originalTriple sp =
      restrictField S01.sampledPlaneWindow (localField 2 sp.1.1) := by
  change restrictField _ (localField 2 (recoordinate 2 sp.1.1
    (sampledChart sp.2 originalTriple))) = _
  rw [sampledChart_original, P46.recoordinate_id]

theorem sampled_finite_completion (ξ : Ioi (0 : ℝ)) (D : DGMetric)
    (sp : State × (Fin 3 → Sphere)) (hp : Function.Injective (trackedPoint sp.2))
    (hm : SampledRegularData ξ D sp) (hc : SampledCovarianceAt ξ D sp) :
    ∃ c : SphereDistance, CompletionAddsMarks c ∧
      ∀ x y : S01.sampledPlaneWindow,
        ENNReal.ofReal (c (pt (x : ℂ), pt (y : ℂ))) =
          localMetric ξ D S01.sampledPlaneWindow
            (restrictField S01.sampledPlaneWindow (localField 2 sp.1.1)) (x, y) := by
  let d := localMetric ξ D S01.sampledPlaneWindow (P46.sampledField originalTriple sp)
  let e := localMetric ξ D S01.sampledPlaneWindow (P46.sampledField freshTriple sp)
  let j := sampledRegularChart sp.2 originalTriple
  let k := sampledRegularChart sp.2 freshTriple
  have hd : P02.IsLocalLengthMetric d := hm.metric originalTriple originalTriple_injective
  have he : P02.IsLocalLengthMetric e := hm.metric freshTriple freshTriple_injective
  have hj := sampledRegularChart_openEmbedding sp.2 originalTriple
  have hk := sampledRegularChart_openEmbedding sp.2 freshTriple
  have hjval (z : S01.sampledPlaneWindow) : j z = pt (z : ℂ) := by
    simp only [j, sampledRegularChart, sampledChart_original, Homeomorph.refl_apply, id_eq]
  have hjr : range j = ST2.punctured := by
    rw [sampledRegularChart_range, sampledChart_original]
    exact image_id _
  have hkr : range k = normalizingMap sp.2 '' ST2.punctured := by
    rw [sampledRegularChart_range, sampledChart_fresh]
  have hden : DenseRange j := by
    change Dense (range j)
    rw [hjr]
    exact punctured_dense
  have hfin : (range j)ᶜ.Finite := by
    rw [hjr]
    simpa only [ST2.punctured, ST2.marks, compl_compl] using finite_range standardMarks
  have hcover : range j ∪ range k = univ := by
    rw [hjr, hkr]
    exact two_charts_cover hp
  have hagree (x y u v : S01.sampledPlaneWindow) (hxu : j x = k u) (hyv : j y = k v) :
      (regularMetric d hd).dist x y ≤ (regularMetric e he).dist u v := by
    have hx : j x ∉ range (trackedPoint sp.2) := old_fresh_overlap_avoids hp
      (hjr ▸ mem_range_self x) (hkr ▸ (hxu ▸ mem_range_self u))
    have hy : j y ∉ range (trackedPoint sp.2) := old_fresh_overlap_avoids hp
      (hjr ▸ mem_range_self y) (hkr ▸ (hyv ▸ mem_range_self v))
    have hdist := sampled_overlap_distances ξ D sp hp hm hc
      originalTriple freshTriple originalTriple_injective freshTriple_injective
      x y u v hx hy hxu hyv
    exact (congrArg ENNReal.toReal hdist).le
  obtain ⟨c, hcm, hcd⟩ := @two_chart_sphere_extension
    S01.sampledPlaneWindow S01.sampledPlaneWindow
    (regularMetric d hd) (regularMetric e he) j k hj hk hden hfin hcover hagree
    (regularMetric_length d hd)
  refine ⟨c, hcm, fun x y => ?_⟩
  have hxy := hcd x y
  change ENNReal.ofReal (c (j x, j y)) = d (x, y) at hxy
  simpa only [hjval, d, sampled_original_field] using hxy

theorem ae_regular_sphere_completion
    (h6 : S01.P2_6) (h9 : S01.P2_9) (h10 : S02.L2_10)
    (hcov : S02.C2_15_sample_covariance)
    (ξ : Ioi (0 : ℝ)) (D : DGMetric) (hD : IsCriticalDG ξ D) :
    ∀ᵐ s ∂(Pcrit : Measure State), ∃ c : SphereDistance, CompletionAddsMarks c ∧
      ∀ x y : S01.sampledPlaneWindow,
        ENNReal.ofReal (c (pt (x : ℂ), pt (y : ℂ))) =
          localMetric ξ D S01.sampledPlaneWindow
            (restrictField S01.sampledPlaneWindow (localField 2 s.1)) (x, y) := by
  letI := P46.stateAndFiniteMarks_probability 3
  have hE : ∀ᵐ sp ∂stateAndFiniteMarks 3,
      ∃ c : SphereDistance, CompletionAddsMarks c ∧
        ∀ x y : S01.sampledPlaneWindow,
          ENNReal.ofReal (c (pt (x : ℂ), pt (y : ℂ))) =
            localMetric ξ D S01.sampledPlaneWindow
              (restrictField S01.sampledPlaneWindow (localField 2 sp.1.1)) (x, y) := by
    filter_upwards [ae_sampledRegularData h6 h9 h10 ξ D hD 3,
      P46.stateAndFiniteMarks_distinct h9 3, hcov ξ D hD 3] with sp hm hp hc
    exact sampled_finite_completion ξ D sp hp hm hc
  have hs := Measure.ae_ae_of_ae_bind
    (P46.measurable_finiteSampleKernel 3).aemeasurable hE
  filter_upwards [hs] with s hs
  have hsp := ae_of_ae_map measurable_prodMk_left.aemeasurable hs
  exact hsp.exists.choose_spec

end CriticalFK.P03
