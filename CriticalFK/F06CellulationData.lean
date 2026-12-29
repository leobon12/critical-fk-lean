import CriticalFK.F06TargetGraphLifts
import CriticalFK.F06GraphTransport
import CriticalFK.F06IndexedMatching

/-! # Finite cellulation data for the controlled recovery construction -/

namespace CriticalFK.F06

open Set Function Metric Topology MoT.Top.Moore

/-- The finite geometric data used by recovery. The grid construction supplies this
record; its fields are not additional hypotheses of Lemma 5.15. -/
structure BufferedCellulation (Y V E F : Type*) [MetricSpace Y] (ε : ℝ) where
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
  vertexOpen : V → Set Y
  vertexOpen_open : ∀ v, IsOpen (vertexOpen v)
  point_mem : ∀ v, chart v 0 ∈ vertexOpen v
  edgeOpen : E → Set Y
  edgeOpen_open : ∀ e, IsOpen (edgeOpen e)
  edge_subset : ∀ e, edge e ⊆ edgeOpen e
  vertex_edge : ∀ e, vertexOpen (source e) ⊆ edgeOpen e ∧
    vertexOpen (target e) ⊆ edgeOpen e
  outside : F → Set Y
  outside_compact : ∀ f, IsCompact (outside f)
  outside_connected : ∀ f, IsConnected (outside f)
  outside_interior : ∀ f, (interior (outside f)).Nonempty
  joining : F → Set Y
  joining_open : ∀ f, IsOpen (joining f)
  outside_joining : ∀ f, outside f ⊆ joining f
  boundary_avoids : ∀ f e, e ∈ boundary f → Disjoint (edgeOpen e) (joining f)
  vertex_outside : ∀ f v, chart v 0 ∉ frontier (face f) → vertexOpen v ⊆ outside f
  control : ∀ f x y, x ∈ closure (outside f)ᶜ → y ∈ closure (face f) → dist y x < ε

namespace BufferedCellulation

variable {Y V E F : Type*} [MetricSpace Y] {ε : ℝ}

theorem isFace (D : BufferedCellulation Y V E F ε) (f : F) : IsFace (D.face f) :=
  D.tiling.face _ (D.faces.symm ▸ mem_range_self f)

theorem face_inj (D : BufferedCellulation Y V E F ε) : Injective D.face :=
  fun _ _ h => D.boundary_inj (congrArg frontier h)

theorem boundary_subset (D : BufferedCellulation Y V E F ε) (f : F) :
    frontier (D.face f) ⊆ ⋃ e, D.edge e := by
  rw [D.frontier_eq]
  exact iUnion₂_subset fun e _ => subset_iUnion _ e

/-- Vertex incidence alone identifies membership in any union of graph edges. -/
theorem lifted_vertex_mem (D : BufferedCellulation Y V E F ε)
    {X : Type*} (p : V → X) (R : E → Set X)
    (hv : ∀ e v, p v ∈ R e ↔ v = D.source e ∨ v = D.target e)
    (f : F) (v : V) :
    p v ∈ (⋃ e ∈ D.boundary f, R e) ↔ D.chart v 0 ∈ frontier (D.face f) := by
  rw [D.frontier_eq]
  simp only [mem_iUnion, hv, D.edge_vertices]

theorem image_boundary (D : BufferedCellulation Y V E F ε)
    {X : Type*} (R : E → Set X) (g : Y → X)
    (hg : ∀ e, g '' D.edge e = R e) (f : F) :
    g '' frontier (D.face f) = ⋃ e ∈ D.boundary f, R e := by
  rw [D.frontier_eq]
  simp only [image_iUnion, hg]

end BufferedCellulation
end CriticalFK.F06
