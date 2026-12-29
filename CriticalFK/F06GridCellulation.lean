import CriticalFK.F06GridSharedArcs
import CriticalFK.F06GridIntersections
import CriticalFK.F06CellulationBuffers

/-! # A concrete finite cellulation in any sphere chart -/

namespace CriticalFK.F06.Grid

open Set Function Metric Topology MoT.Top.Moore

theorem exists_grid_cellulation {Y : Type*} [MetricSpace Y]
    (hY : SphereLike Y) {ψ : ℂ → Y} (hψ : IsOpenEmbedding ψ)
    {n : ℕ} (hn : 2 ≤ n) (a : ℝ) {h : ℝ} (hh : 0 < h) :
    ∃ C : Cellulation Y (Vertex n) (Edge n) (FaceIndex n),
      C.face = face ψ a h ∧ ∀ v, C.chart v 0 = ψ (point a h v) := by
  let φ : Vertex n → ℂ → Y := fun v z => ψ (z + point a h v)
  have hφ : ∀ v, IsOpenEmbedding (φ v) := fun v =>
    hψ.comp (Homeomorph.addRight (point a h v)).isOpenEmbedding
  have hφ0 : ∀ v, φ v 0 = ψ (point a h v) := fun v => by simp [φ]
  have hφi : Injective (fun v => φ v 0) := by
    simpa only [hφ0,Function.comp_def] using hψ.injective.comp (point_injective a hh.ne')
  have hmem : ∀ v S, φ v 0 ∈ ψ '' S ↔ point a h v ∈ S := by
    intro v S
    rw [hφ0]
    exact hψ.injective.mem_set_image
  have hbdmem : ∀ (f : FaceIndex n) v, φ v 0 ∈ frontier (face ψ a h f) ↔ point a h v ∈ faceBoundary a h f := by
    intro f v
    rw [face_frontier hY hψ (n := n) (by omega) a hh,hmem]
  obtain ⟨T,hTF⟩ := exists_grid_tiling hY hψ hn a hh
  refine ⟨{
    chart := φ
    chart_open := hφ
    point_inj := hφi
    source := source
    target := target
    ends_ne := source_ne_target
    edge := fun e => ψ '' edgeSet a h e
    edge_arc := ?_
    edge_vertices := ?_
    edge_inter := ?_
    tiling := T
    face := face ψ a h
    faces := hTF
    boundary_inj := ?_
    boundary := faceEdges
    frontier_eq := ?_
    induced := ?_
    shared := ?_ },rfl,hφ0⟩
  · intro e
    simp only [hφ0]
    exact arc_image (edge_arc a hh.ne' e) hψ.continuous hψ.injective
  · intro e v
    rw [hmem]
    exact vertex_mem_edge a hh e v
  · intro e f hef y hy
    rw [← image_inter hψ.injective] at hy
    obtain ⟨z,hz,rfl⟩ := hy
    obtain ⟨v,rfl⟩ := edge_inter_vertices a hh hef hz
    exact ⟨v,hφ0 v⟩
  · intro f g he
    apply faceBoundary_injective hn a hh
    apply hψ.injective.image_injective
    change frontier (face ψ a h f) = frontier (face ψ a h g) at he
    simpa only [face_frontier hY hψ (n := n) (by omega) a hh] using he
  · intro f
    rw [face_frontier hY hψ (n := n) (by omega) a hh,faceBoundary_edges (by omega) a hh]
    simp only [image_iUnion]
  · intro f e he
    simp only [hbdmem]
    cases f with
    | none =>
      simpa only [faceBoundary,vertex_mem_outerFrontier (n := n) (by omega) a hh] using
        nonouter_edge_endpoint hn he
    | some c =>
      simpa only [faceBoundary,vertex_mem_cellFrontier a hh] using noncell_edge_endpoint c he
  · intro e
    obtain ⟨f,g,v,w,hA,he⟩ := edge_shared_arc hn a hh e
    refine ⟨f,g,v,w,?_,?_⟩
    · rw [face_frontier hY hψ (n := n) (by omega) a hh,face_frontier hY hψ (n := n) (by omega) a hh,
        ← image_inter hψ.injective,hφ0,hφ0]
      exact arc_image hA hψ.continuous hψ.injective
    · rw [face_frontier hY hψ (n := n) (by omega) a hh,face_frontier hY hψ (n := n) (by omega) a hh,
        ← image_inter hψ.injective]
      exact image_mono he

end CriticalFK.F06.Grid
