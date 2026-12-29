import CriticalFK.P03RegularMetric
import CriticalFK.P03SphereLength
import CriticalFK.P03MetricExtension
import IGBlueprint.Lib.CurveBorel

/-! Completion on the fixed underlying sphere, with its prescribed topology. -/
noncomputable section
open Set Filter Topology UniformSpace IGBlueprint
open LQGMetric.MetricGeometry
open scoped ENNReal
namespace CriticalFK.P03

def sphereDistanceOfMetric (m : MetricSpace ST2.Sphere)
    (ht : m.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace ST2.Sphere)) : ST2.SphereDistance := by
  letI : MetricSpace ST2.Sphere := m.replaceTopology ht.symm
  exact ⟨fun p => m.dist p.1 p.2, continuous_dist⟩

@[simp] theorem sphereDistanceOfMetric_apply (m : MetricSpace ST2.Sphere)
    (ht : m.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace ST2.Sphere)) (x y : ST2.Sphere) :
    sphereDistanceOfMetric m ht (x, y) = m.dist x y := rfl

theorem completionAddsMarks_of_metric (m : MetricSpace ST2.Sphere)
    (ht : m.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace ST2.Sphere)) :
    ST2.CompletionAddsMarks (sphereDistanceOfMetric m ht) := by
  letI m' : MetricSpace ST2.Sphere := m.replaceTopology ht.symm
  refine ⟨m', rfl, fun _ _ => rfl, ?_⟩
  apply completion_isometry (Subtype.val : ST2.punctured → ST2.Sphere)
    isometry_subtype_coe
  change Dense (range (Subtype.val : ST2.punctured → ST2.Sphere))
  simpa only [Subtype.range_coe] using punctured_dense

theorem regular_pt_range :
    range (fun z : S01.sampledPlaneWindow => pt (z : ℂ)) = ST2.punctured := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact (pt_mem_punctured_iff_regular z).mpr z.2
  · intro hx
    obtain ⟨z, hz⟩ := regular_chart_surjective ⟨x, hx⟩
    exact ⟨z, hz⟩

theorem regular_pt_embedding :
    Topology.IsEmbedding (fun z : S01.sampledPlaneWindow => pt (z : ℂ)) :=
  OnePoint.isOpenEmbedding_coe.isEmbedding.comp
    (Topology.IsEmbedding.subtypeVal : Topology.IsEmbedding
      (Subtype.val : S01.sampledPlaneWindow → ℂ))

/-- The topological completion is converted to a continuous distance on the fixed sphere. -/
theorem sphere_extension_of_dense_length {Y : Type*} [MetricSpace Y]
    (j : Y → ST2.Sphere) (hj : Topology.IsEmbedding j) (hden : DenseRange j)
    (hfin : (range j)ᶜ.Finite) (hs : ShrinkingDiameters j) (hY : IsLengthSpace Y) :
    ∃ c : ST2.SphereDistance, ST2.CompletionAddsMarks c ∧
      ∀ x y : Y, ENNReal.ofReal (c (j x, j y)) = edist x y := by
  letI : MetricSpace ST2.Sphere := Lib.CurveBorel.sphMetric
  obtain ⟨⟨e, he⟩, -, hlen⟩ := finite_compactification j hj hden hfin hs hY
  let m : MetricSpace ST2.Sphere := e.symm.isEmbedding.comapMetricSpace e.symm
  have ht : m.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace ST2.Sphere) := rfl
  refine ⟨sphereDistanceOfMetric m ht, completionAddsMarks_of_metric m ht, ?_⟩
  intro x y
  change ENNReal.ofReal (dist (e.symm (j x)) (e.symm (j y))) = edist x y
  rw [← he x, ← he y, e.symm_apply_apply, e.symm_apply_apply, ← edist_dist]
  exact Completion.coe_isometry.edist_eq x y

/-- Shrinking local diameters suffice for the finite continuous sphere code.
The equality is with the original local distance, including all regular pairs. -/
theorem sphere_extension_of_shrinking
    (d : P02.Distance S01.sampledPlaneWindow) (hd : P02.IsLocalLengthMetric d)
    (hs : @ShrinkingDiameters S01.sampledPlaneWindow ST2.Sphere
      (regularMetric d hd) (inferInstance : TopologicalSpace ST2.Sphere)
      (fun z => pt (z : ℂ))) :
    ∃ c : ST2.SphereDistance, ST2.CompletionAddsMarks c ∧
      ∀ x y : S01.sampledPlaneWindow,
        ENNReal.ofReal (c (pt (x : ℂ), pt (y : ℂ))) = d (x, y) := by
  have hden : DenseRange (fun z : S01.sampledPlaneWindow => pt (z : ℂ)) := by
    change Dense (range _)
    rw [regular_pt_range]
    exact punctured_dense
  have hfin : (range (fun z : S01.sampledPlaneWindow => pt (z : ℂ)))ᶜ.Finite := by
    rw [regular_pt_range, ST2.punctured, compl_compl]
    exact Set.finite_range ST2.standardMarks
  exact @sphere_extension_of_dense_length S01.sampledPlaneWindow
    (regularMetric d hd) (fun z => pt (z : ℂ)) regular_pt_embedding hden hfin hs
      (regularMetric_length d hd)

end CriticalFK.P03
