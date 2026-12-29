import CriticalFK.F13FlagMeasure
import CriticalFK.F13FiniteEmbedded
import CriticalFK.F13MeshReadout

/-! The flag-area / vertex-area discrepancy is bounded by the maximum flag diameter. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Classical ENNReal NNReal
namespace CriticalFK.F13

theorem flag_corner_dist_le_mesh {n : ℕ+} (M : ST1.PlanarMap n)
    (x : ST1.MarkTriple M.val) (t : ST1.Flag n) (p : ST1.Triangle) :
    dist (embeddedVertex M x ((ST1.vertexGraph M.val).connectedComponentMk t.1))
      (ST4.uniformization M x (ST1.flagInclusion M.val t p)) ≤ ST4.flagMesh M x := by
  unfold embeddedVertex
  rw [vertexPoint_mk M.val t.1 t.2]
  let R (t : ST1.Flag n) := range (fun p : ST1.Triangle =>
    ST4.uniformization M x (ST1.flagInclusion M.val t p))
  calc
    _ ≤ Metric.diam (R t) := Metric.dist_le_diam_of_mem Metric.isBounded_of_compactSpace
      (mem_range_self _) (mem_range_self _)
    _ ≤ sSup (range (fun t => Metric.diam (R t))) :=
      le_csSup (Set.finite_range _).bddAbove (mem_range_self t)
    _ ≤ _ := Real.le_coe_toNNReal _

theorem vertexArea_prokhorov_le_mesh (h : ST4.FiniteMeasureFacts) {n : ℕ+}
    (M : ST1.PlanarMap n) (x : ST1.MarkTriple M.val) :
    levyProkhorovEDist (vertexArea M x : Measure ST3.Sphere)
      (ST4.embeddedArea M x : Measure ST3.Sphere) ≤ (ST4.flagMesh M x : ℝ≥0∞) := by
  let f : ST1.Flag n × ST1.Triangle → ST3.Sphere := fun q =>
    ST4.uniformization M x (ST1.flagInclusion M.val q.1 q.2)
  let g : ST1.Flag n × ST1.Triangle → ST3.Sphere := fun q =>
    embeddedVertex M x ((ST1.vertexGraph M.val).connectedComponentMk q.1.1)
  have hf : Measurable f :=
    ((ST4.uniformization M x).continuous.comp continuous_quotient_mk').measurable
  have hg : Measurable g :=
    (measurable_of_finite (fun t : ST1.Flag n =>
      embeddedVertex M x ((ST1.vertexGraph M.val).connectedComponentMk t.1))).comp
        measurable_fst
  have hv : Measurable (fun q : ST1.Flag n × ST1.Triangle =>
      (ST1.vertexGraph M.val).connectedComponentMk q.1.1) :=
    (measurable_of_finite (fun t : ST1.Flag n =>
      (ST1.vertexGraph M.val).connectedComponentMk t.1)).comp measurable_fst
  have hfm : (disjointFlagArea n).map f = (ST4.embeddedArea M x : Measure ST3.Sphere) := by
    rw [ST4.embeddedArea_exact_of h, ST4.pushedArea, ← disjointFlagArea_quotient M.val]
    exact (Measure.map_map (ST4.uniformization M x).continuous.measurable
      (show Measurable (fun q : ST1.Flag n × ST1.Triangle =>
        ST1.flagInclusion M.val q.1 q.2) from continuous_quotient_mk'.measurable)).symm
  have hgm : (disjointFlagArea n).map g = (vertexArea M x : Measure ST3.Sphere) := by
    change _ = (ST4.degreeMeasure M).map (embeddedVertex M x)
    rw [← disjointFlagArea_vertices M,
      Measure.map_map (show Measurable (embeddedVertex M x) from measurable_from_top) hv]
    rfl
  have hp := prokhorov_map_dist_le (disjointFlagArea n) hg hf
    (fun q => flag_corner_dist_le_mesh M x q.1 q.2)
  simpa only [hgm, hfm, ENNReal.ofReal_coe_nnreal] using hp

theorem finite_meshRepresents (h : ST4.FiniteSetup) {n : ℕ+}
    (M : ST1.PlanarMap n) (A : Finset (ST1.Edge n)) (x : ST1.MarkTriple M.val)
    (a : ℝ≥0) (ha : 0 < a) :
    MeshRepresents (ST4.labeledValue M A x a) (toGHPspace (ST4.finiteMM M a)) := by
  have hr := representsFinite_embedded h.2.1.1 x
    (finiteMM_represents M (h.2.1.2.2.2.2.1 n M) a ha)
  let d : EmbeddedData := ⟨(vertexArea M x, ST4.distanceGraph M x a), _, hr⟩
  exact ⟨d, rfl, vertexArea_prokhorov_le_mesh h.1 M x,
    embeddedReadout_eq d (ST4.finiteMM M a) hr⟩

end CriticalFK.F13
