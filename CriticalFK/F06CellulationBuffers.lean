import CriticalFK.F06CellulationData
import CriticalFK.F06EmbeddedRectangles

/-! # Adding Jordan buffers to a finite sphere cellulation -/

namespace CriticalFK.F06

open Set Function Metric Topology MoT.Top.Moore MoT.Pf.S01_M4

/-- The geometric incidence data, before any metric buffers have been chosen. -/
structure Cellulation (Y V E F : Type*) [MetricSpace Y] where
  chart : V → ℂ → Y
  chart_open : ∀ v, IsOpenEmbedding (chart v)
  point_inj : Injective (fun v => chart v 0)
  source : E → V
  target : E → V
  ends_ne : ∀ e, source e ≠ target e
  edge : E → Set Y
  edge_arc : ∀ e, IsArc (edge e) (chart (source e) 0) (chart (target e) 0)
  edge_vertices : ∀ e v, chart v 0 ∈ edge e ↔ v = source e ∨ v = target e
  edge_inter : ∀ e f, e ≠ f → edge e ∩ edge f ⊆ range (fun v => chart v 0)
  tiling : Tiling Y
  face : F → Set Y
  faces : tiling.faces = range face
  boundary_inj : Injective (fun f => frontier (face f))
  boundary : F → Set E
  frontier_eq : ∀ f, frontier (face f) = ⋃ e ∈ boundary f, edge e
  induced : ∀ f e, e ∉ boundary f →
    chart (source e) 0 ∉ frontier (face f) ∨ chart (target e) 0 ∉ frontier (face f)
  shared : ∀ e, ∃ f g v w,
    IsArc (frontier (face f) ∩ frontier (face g)) (chart v 0) (chart w 0) ∧
    edge e ⊆ frontier (face f) ∩ frontier (face g)

theorem buffer_cellulation {Y V E F : Type*} [MetricSpace Y] [Finite F]
    (hY : SphereLike Y) (C : Cellulation Y V E F)
    (B U : F → Set Y) (hB : ∀ f, IsFace (B f)) (hU : ∀ f, IsOpen (U f))
    (hface : ∀ f, closure (C.face f) ⊆ U f) (hUB : ∀ f, closure (U f) ⊆ B f)
    (hvertices : ∀ f v, C.chart v 0 ∉ frontier (C.face f) → C.chart v 0 ∉ closure (B f))
    {ε : ℝ} (hcontrol : ∀ f x y, x ∈ closure (B f) → y ∈ closure (C.face f) → dist y x < ε) :
    Nonempty (BufferedCellulation Y V E F ε) := by
  classical
  have := hY.compact
  let T : E → Set Y := fun e => ⋂ f, ⋂ (_ : e ∈ C.boundary f), U f
  let O : V → Set Y := fun v => ⋂ f,
    if C.chart v 0 ∈ frontier (C.face f) then U f else (closure (B f))ᶜ
  have hT : ∀ e, IsOpen (T e) := fun _ => isOpen_iInter_of_finite fun f =>
    isOpen_iInter_of_finite fun _ => hU f
  have hO : ∀ v, IsOpen (O v) := by
    intro v
    apply isOpen_iInter_of_finite
    intro f
    split_ifs
    · exact hU f
    · exact isClosed_closure.isOpen_compl
  have hbd : ∀ f e, e ∈ C.boundary f → C.edge e ⊆ frontier (C.face f) := by
    intro f e he x hx
    rw [C.frontier_eq]
    exact mem_iUnion₂.2 ⟨e,he,hx⟩
  have hpO : ∀ v, C.chart v 0 ∈ O v := by
    intro v
    apply mem_iInter.2
    intro f
    split_ifs with hv
    · exact hface f (frontier_subset_closure hv)
    · exact hvertices f v hv
  have hAT : ∀ e, C.edge e ⊆ T e := by
    intro e x hx
    exact mem_iInter.2 fun f => mem_iInter.2 fun he =>
      hface f (frontier_subset_closure (hbd f e he hx))
  have hends : ∀ e, O (C.source e) ⊆ T e ∧ O (C.target e) ⊆ T e := by
    intro e
    have hend : ∀ v, C.chart v 0 ∈ C.edge e → O v ⊆ T e := by
      intro v hv x hx
      refine mem_iInter.2 fun f => mem_iInter.2 fun he => ?_
      have h := mem_iInter.1 hx f
      simpa only [ite_eq_left (hbd f e he hv)] using h
    exact ⟨hend _ (ends_mem_of_isArc (C.edge_arc e)).1,
      hend _ (ends_mem_of_isArc (C.edge_arc e)).2⟩
  refine ⟨{
    chart := C.chart
    chart_open := C.chart_open
    point_inj := C.point_inj
    source := C.source
    target := C.target
    ends_ne := C.ends_ne
    edge := C.edge
    edge_arc := C.edge_arc
    edge_vertices := C.edge_vertices
    edge_inter := C.edge_inter
    tiling := C.tiling
    face := C.face
    faces := C.faces
    boundary_inj := C.boundary_inj
    boundary := C.boundary
    frontier_eq := C.frontier_eq
    induced := C.induced
    shared := C.shared
    vertexOpen := O
    vertexOpen_open := hO
    point_mem := hpO
    edgeOpen := T
    edgeOpen_open := hT
    edge_subset := hAT
    vertex_edge := hends
    outside := fun f => (B f)ᶜ
    outside_compact := fun f => (hB f).1.isClosed_compl.isCompact
    outside_connected := fun f => isConnected_compl_face hY (hB f)
    outside_interior := ?_
    joining := fun f => (closure (U f))ᶜ
    joining_open := fun _ => isClosed_closure.isOpen_compl
    outside_joining := fun f _ hx hy => hx (hUB f hy)
    boundary_avoids := ?_
    vertex_outside := ?_
    control := ?_ }⟩
  · intro f
    rw [interior_compl]
    exact (exterior_face hY (hB f)).1.2.1.nonempty
  · intro f e he
    exact disjoint_left.2 fun x hx hy => hy (subset_closure (mem_iInter.1 (mem_iInter.1 hx f) he))
  · intro f v hv x hx hxB
    have hh := mem_iInter.1 hx f
    rw [ite_eq_right hv] at hh
    exact hh (subset_closure hxB)
  · simpa only [compl_compl] using hcontrol

end CriticalFK.F06
