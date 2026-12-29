import CriticalFK.F13VertexGeometry
import CriticalFK.F13FiniteRepresentation
import CriticalFK.F13Readout

/-! The finite metric-measure representative has exactly ST4's embedded distance graph. -/
noncomputable section
open Set Topology MeasureTheory
open scoped Classical
open scoped NNReal
namespace CriticalFK.F13

def embeddedVertex {n : ℕ+} (M : ST1.PlanarMap n) (x : ST1.MarkTriple M.val)
    (v : ST1.Vertex M.val) : ST3.Sphere :=
  ST4.uniformization M x (ST4.vertexPoint M.val v)

def vertexArea {n : ℕ+} (M : ST1.PlanarMap n) (x : ST1.MarkTriple M.val) :
    ST3.AreaMeasure := by
  haveI := degreeMeasure_probability M
  exact ⟨(ST4.degreeMeasure M).map (embeddedVertex M x), inferInstance⟩

theorem embeddedVertex_injective (hu : ST4.UniformizationExists) {n : ℕ+}
    (M : ST1.PlanarMap n) (x : ST1.MarkTriple M.val) :
    Function.Injective (embeddedVertex M x) := by
  obtain ⟨e, he⟩ := (ST4.uniformization_spec_of hu M x).1.1
  exact (show Function.Injective (ST4.uniformization M x) from he ▸ e.injective).comp
    (vertexPoint_injective M.val)

theorem representsFinite_embedded (hu : ST4.UniformizationExists) {n : ℕ+}
    {M : ST1.PlanarMap n} {a : ℝ≥0} {X : CompactMM.{0}}
    (x : ST1.MarkTriple M.val) (h : ST4.RepresentsFinite M a X) :
    RepresentsEmbedded (vertexArea M x) (ST4.distanceGraph M x a) X := by
  have hp := representsFinite_probability h
  obtain ⟨e, he, hem, hμ⟩ := h
  letI : Finite X := Finite.of_surjective e e.surjective
  let i : X → ST3.Sphere := fun z => embeddedVertex M x (e.symm z)
  have hi : Continuous i := continuous_of_discreteTopology
  refine ⟨hp, i, hi, (embeddedVertex_injective hu M x).comp e.symm.injective, ?_, ?_⟩
  · rw [hμ, Measure.map_map hi.measurable hem]
    congr 1
    funext v
    exact congrArg (embeddedVertex M x) (e.symm_apply_apply v)
  · ext p
    constructor
    · rintro ⟨⟨u, v⟩, rfl⟩
      refine ⟨ST4.embeddedPair M x a (e.symm u, e.symm v),
        ⟨(e.symm u, e.symm v), rfl⟩, ?_⟩
      change ((i u, i v), ((a * (ST1.graphDistance M.val (e.symm u) (e.symm v) : ℝ≥0) : ℝ≥0) : ℝ)) =
        ((i u, i v), dist u v)
      rw [NNReal.coe_mul, NNReal.coe_natCast, ← he, e.apply_symm_apply, e.apply_symm_apply]
    · rintro ⟨q, ⟨⟨u, v⟩, rfl⟩, rfl⟩
      refine ⟨(e u, e v), ?_⟩
      change ((embeddedVertex M x (e.symm (e u)), embeddedVertex M x (e.symm (e v))),
        dist (e u) (e v)) = _
      simp only [e.symm_apply_apply, he]
      rfl

end CriticalFK.F13
