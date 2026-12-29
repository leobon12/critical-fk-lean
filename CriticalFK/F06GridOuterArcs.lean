import CriticalFK.F06GridTiling
import CriticalFK.F06RectangleIntersections

/-! # A boundary cell shares a single arc with the exterior -/

namespace CriticalFK.F06.Grid

open Set Function Topology MoT.Top.Moore

theorem cell_corners_image {n : ℕ} (a h : ℝ) (c : Cell n) :
    rectCorners (a+h*(c.1 : ℕ)) (a+h*((c.1 : ℕ)+1))
      (a+h*(c.2 : ℕ)) (a+h*((c.2 : ℕ)+1)) = point a h '' cellVertices c := by
  simp [rectCorners,cellVertices,point]

theorem cell_outer_inter_arc {n : ℕ} (hn : 2 ≤ n) (a : ℝ) {h : ℝ}
    (hh : 0 < h) (c : Cell n)
    (htouch : (c.1 : ℕ) = 0 ∨ (c.1 : ℕ)+1 = n ∨
      (c.2 : ℕ) = 0 ∨ (c.2 : ℕ)+1 = n) :
    ∃ v w : Vertex n, IsArc (frontier (cellFace a h c) ∩ frontier (outerRect n a h))
      (point a h v) (point a h w) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hi : (c.1 : ℝ)+1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt c.1.isLt
  have hj : (c.2 : ℝ)+1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt c.2.isLt
  have hi0 : (0 : ℝ) ≤ c.1 := Nat.cast_nonneg _
  have hj0 : (0 : ℝ) ≤ c.2 := Nat.cast_nonneg _
  rw [cellFace,outerRect,nested_rectangle_frontiers
    (by linarith) (by linarith) (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)]
  have hlr : ¬ (decide (a+h*(c.1 : ℕ) = a) = true ∧
      decide (a+h*((c.1 : ℕ)+1) = a+h*n) = true) := by
    simp only [decide_eq_true_eq]
    rintro ⟨h0,h1⟩
    nlinarith
  have hbt : ¬ (decide (a+h*(c.2 : ℕ) = a) = true ∧
      decide (a+h*((c.2 : ℕ)+1) = a+h*n) = true) := by
    simp only [decide_eq_true_eq]
    rintro ⟨h0,h1⟩
    nlinarith
  have hne : decide (a+h*(c.1 : ℕ) = a) = true ∨
      decide (a+h*((c.1 : ℕ)+1) = a+h*n) = true ∨
      decide (a+h*(c.2 : ℕ) = a) = true ∨
      decide (a+h*((c.2 : ℕ)+1) = a+h*n) = true := by
    simp only [decide_eq_true_eq]
    rcases htouch with ht | ht | ht | ht
    · exact Or.inl (by simp [ht])
    · exact Or.inr (Or.inl (by exact_mod_cast congrArg (fun k : ℝ => a+h*k) (by exact_mod_cast ht : (c.1 : ℝ)+1=n)))
    · exact Or.inr (Or.inr (Or.inl (by simp [ht])))
    · exact Or.inr (Or.inr (Or.inr (by exact_mod_cast congrArg (fun k : ℝ => a+h*k) (by exact_mod_cast ht : (c.2 : ℝ)+1=n))))
  obtain ⟨p,hp,q,hq,hA⟩ := rectangle_piece_arc
    (by linarith : a+h*(c.1 : ℕ) < a+h*((c.1 : ℕ)+1))
    (by linarith : a+h*(c.2 : ℕ) < a+h*((c.2 : ℕ)+1)) _ _ _ _ hlr hbt hne
  rw [cell_corners_image a h c] at hp hq
  obtain ⟨v,-,rfl⟩ := hp
  obtain ⟨w,-,rfl⟩ := hq
  exact ⟨v,w,hA⟩

theorem outer_edge_cell_touch {n : ℕ} (c : Cell n) {e : Edge n}
    (hc : e ∈ cellEdges c) (he : e ∈ outerEdges) :
    (c.1 : ℕ) = 0 ∨ (c.1 : ℕ)+1 = n ∨ (c.2 : ℕ) = 0 ∨ (c.2 : ℕ)+1 = n := by
  have hi := c.1.isLt
  have hj := c.2.isLt
  rcases hc with rfl | rfl | rfl | rfl <;>
    simp only [outerEdges,mem_ofPred_eq,Fin.val_castSucc,Fin.val_succ] at he <;> omega

theorem outer_edge_shared_arc {n : ℕ} (hn : 2 ≤ n) (a : ℝ) {h : ℝ}
    (hh : 0 < h) {c : Cell n} {e : Edge n} (hc : e ∈ cellEdges c) (he : e ∈ outerEdges) :
    ∃ f g : FaceIndex n, ∃ v w : Vertex n,
      IsArc (faceBoundary a h f ∩ faceBoundary a h g) (point a h v) (point a h w) ∧
      edgeSet a h e ⊆ faceBoundary a h f ∩ faceBoundary a h g := by
  obtain ⟨v,w,hA⟩ := cell_outer_inter_arc hn a hh c (outer_edge_cell_touch c hc he)
  refine ⟨some c,none,v,w,hA,?_⟩
  intro z hz
  constructor
  · change z ∈ frontier (cellFace a h c)
    rw [cellFace_frontier a hh]
    exact mem_iUnion₂.2 ⟨e,hc,hz⟩
  · change z ∈ frontier (outerRect n a h)
    rw [outerRect_frontier (by omega) a hh]
    exact mem_iUnion₂.2 ⟨e,he,hz⟩

end CriticalFK.F06.Grid
