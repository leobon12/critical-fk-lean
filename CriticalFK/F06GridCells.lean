import CriticalFK.F06GridGeometry
import CriticalFK.F06GridIncidence
import CriticalFK.F06Rectangles

/-! # The bounded faces of the target grid -/

namespace CriticalFK.F06.Grid

open Set Metric Topology MoT.Top.Moore

def cellFace {n : ℕ} (a h : ℝ) (c : Cell n) : Set ℂ :=
  openRect (a+h*(c.1 : ℕ)) (a+h*((c.1 : ℕ)+1))
    (a+h*(c.2 : ℕ)) (a+h*((c.2 : ℕ)+1))

theorem cellFace_face {n : ℕ} (a : ℝ) {h : ℝ} (hh : 0 < h) (c : Cell n) :
    IsFace (cellFace a h c) := by
  apply isFace_openRect <;> linarith

theorem cellFace_frontier {n : ℕ} (a : ℝ) {h : ℝ} (hh : 0 < h) (c : Cell n) :
    frontier (cellFace a h c) = ⋃ e ∈ cellEdges c, edgeSet a h e := by
  rw [cellFace, frontier_openRect_segments (by linarith) (by linarith)]
  simp [cellEdges, edgeSet, point, source, target]

theorem vertex_mem_cellFrontier {n : ℕ} (a : ℝ) {h : ℝ} (hh : 0 < h)
    (c : Cell n) (v : Vertex n) :
    point a h v ∈ frontier (cellFace a h c) ↔ v ∈ cellVertices c := by
  rw [cellFace_frontier a hh]
  constructor
  · intro hv
    obtain ⟨e, he, hve⟩ := mem_iUnion₂.1 hv
    obtain hs := (mem_cellEdges_iff c e).1 he
    rcases (vertex_mem_edge a hh e v).1 hve with rfl | rfl
    · exact hs.1
    · exact hs.2
  · intro hv
    rcases (mem_cellVertices c v).1 hv with ⟨h1 | h1,h2 | h2⟩
    · refine mem_iUnion₂.2 ⟨.inl (c.1,c.2.castSucc),Or.inl rfl,?_⟩
      exact (vertex_mem_edge a hh _ v).2 (Or.inl (Prod.ext (Fin.ext h1) (Fin.ext h2)))
    · refine mem_iUnion₂.2 ⟨.inl (c.1,c.2.succ),Or.inr (Or.inl rfl),?_⟩
      exact (vertex_mem_edge a hh _ v).2 (Or.inl (Prod.ext (Fin.ext h1) (Fin.ext h2)))
    · refine mem_iUnion₂.2 ⟨.inl (c.1,c.2.castSucc),Or.inl rfl,?_⟩
      exact (vertex_mem_edge a hh _ v).2 (Or.inr (Prod.ext (Fin.ext h1) (Fin.ext h2)))
    · refine mem_iUnion₂.2 ⟨.inl (c.1,c.2.succ),Or.inr (Or.inl rfl),?_⟩
      exact (vertex_mem_edge a hh _ v).2 (Or.inr (Prod.ext (Fin.ext h1) (Fin.ext h2)))

end CriticalFK.F06.Grid
