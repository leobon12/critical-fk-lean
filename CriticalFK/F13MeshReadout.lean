import CriticalFK.F13Readout
import CriticalFK.ST3Joint

open Set Filter Topology TopologicalSpace MeasureTheory Metric
open scoped ENNReal NNReal

namespace CriticalFK.F13

/-- The area can still be on flags: its Prokhorov displacement from the vertex
area is bounded by the mesh. The graph retains the whole vertex set. -/
def MeshRepresents (w : ST3.JointWithMesh) (z : GHPspace.{0}) : Prop :=
  ∃ d : EmbeddedData, d.val.2 = ST3.jointGraph w.1 ∧
    levyProkhorovEDist (d.val.1 : Measure ST3.Sphere)
      (ST3.jointArea w.1 : Measure ST3.Sphere) ≤ (w.2 : ℝ≥0∞) ∧ embeddedReadout d = z

/-- At zero mesh the input area is the embedded intrinsic measure. -/
def LimitRepresents (w : ST3.JointState) (z : GHPspace.{0}) : Prop :=
  ∃ d : EmbeddedData, d.val.1 = ST3.jointArea w ∧
    d.val.2 = ST3.jointGraph w ∧ embeddedReadout d = z

theorem meshRepresents_tendsto (u : ℕ → ST3.JointWithMesh) (v : ℕ → GHPspace.{0})
    (x : ST3.JointState) (y : GHPspace.{0})
    (huv : ∀ n, MeshRepresents (u n) (v n)) (hxy : LimitRepresents x y)
    (hu : Tendsto u atTop (𝓝 (x, (0 : ℝ≥0)))) : Tendsto v atTop (𝓝 y) := by
  choose d hdg hdp hdv using huv
  obtain ⟨e, hea, heg, hey⟩ := hxy
  have harea : Tendsto (fun n => ST3.jointArea (u n).1) atTop (𝓝 (ST3.jointArea x)) :=
    (continuous_fst.tendsto x).comp hu.fst_nhds
  have hgraph : Tendsto (fun n => ST3.jointGraph (u n).1) atTop (𝓝 (ST3.jointGraph x)) :=
    ((continuous_fst.comp continuous_snd).tendsto x).comp hu.fst_nhds
  have hr : Tendsto (fun n => ((u n).2 : ℝ≥0∞)) atTop (𝓝 0) := by
    convert! ENNReal.continuous_coe.tendsto 0 |>.comp hu.snd_nhds using 1
  have hp := (weak_iff_prokhorov _ _).mp harea
  have hearea : Tendsto (fun n => (d n).val.1) atTop (𝓝 e.val.1) := by
    apply (weak_iff_prokhorov _ _).mpr
    rw [hea]
    have hb : Tendsto (fun n => ((u n).2 : ℝ≥0∞) +
        levyProkhorovEDist (ST3.jointArea (u n).1 : Measure ST3.Sphere)
          (ST3.jointArea x : Measure ST3.Sphere)) atTop (𝓝 0) := by
      simpa only [zero_add] using hr.add hp
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb (fun _ => bot_le)
    intro n
    exact (levyProkhorovEDist_triangle _ (ST3.jointArea (u n).1 : Measure ST3.Sphere) _).trans
      (add_le_add (hdp n) le_rfl)
  have hegraph : Tendsto (fun n => (d n).val.2) atTop (𝓝 e.val.2) := by
    simpa only [hdg, heg] using hgraph
  have hd : Tendsto d atTop (𝓝 e) := tendsto_subtype_rng.mpr
    (hearea.prodMk_nhds hegraph)
  simpa only [Function.comp_def, hdv, hey] using embeddedReadout_continuous_core.tendsto e |>.comp hd

/-- Pointwise flag-mesh control supplies the displacement used in the law theorem. -/
theorem meshRepresents_of_projection_core (w : ST3.JointWithMesh) (X : CompactMM.{0})
    (i : X → ST3.Sphere) (hi : Continuous i) (hinj : Function.Injective i)
    (p : ST3.Sphere → X) (hp : Measurable p)
    (hμ : X.measure = (ST3.jointArea w.1 : Measure ST3.Sphere).map p)
    (hg : distanceGraph i dist = (coordinateGraph (ST3.jointGraph w.1) : Set _))
    (hmesh : ∀ z, dist (i (p z)) z ≤ (w.2 : ℝ)) : MeshRepresents w (toGHPspace X) := by
  haveI : IsProbabilityMeasure X.measure := by rw [hμ]; infer_instance
  let a : ST3.AreaMeasure := (ST3.jointArea w.1).map (i ∘ p)
  have hXi : X.measure.map i = (a : Measure ST3.Sphere) := by
    rw [hμ, Measure.map_map hi.measurable hp]; rfl
  have hrep : RepresentsEmbedded a (ST3.jointGraph w.1) X :=
    ⟨inferInstance, i, hi, hinj, hXi, hg⟩
  let d : EmbeddedData := ⟨(a, ST3.jointGraph w.1), X, hrep⟩
  refine ⟨d, rfl, ?_, embeddedReadout_eq d X hrep⟩
  have h := prokhorov_map_dist_le (ST3.jointArea w.1 : Measure ST3.Sphere)
    (hi.measurable.comp hp) measurable_id hmesh
  simpa only [d, a, ProbabilityMeasure.toMeasure_map, Measure.map_id,
    ENNReal.ofReal_coe_nnreal] using h

end CriticalFK.F13
