import CriticalFK.F06Grid

/-! # The induced face cycles of the rectangular grid -/

namespace CriticalFK.F06.Grid

open Set

theorem mem_cellVertices {n : ℕ} (c : Cell n) (v : Vertex n) :
    v ∈ cellVertices c ↔
      ((v.1 : ℕ) = c.1 ∨ (v.1 : ℕ) = (c.1 : ℕ) + 1) ∧
      ((v.2 : ℕ) = c.2 ∨ (v.2 : ℕ) = (c.2 : ℕ) + 1) := by
  constructor
  · intro hv
    rcases hv with hv | hv | hv | hv <;> subst v <;> simp
  · rintro ⟨h1 | h1, h2 | h2⟩
    · exact Or.inl (Prod.ext (Fin.ext h1) (Fin.ext h2))
    · exact Or.inr (Or.inr (Or.inl (Prod.ext (Fin.ext h1) (Fin.ext h2))))
    · exact Or.inr (Or.inl (Prod.ext (Fin.ext h1) (Fin.ext h2)))
    · exact Or.inr (Or.inr (Or.inr (Prod.ext (Fin.ext h1) (Fin.ext h2))))

theorem mem_cellEdges_iff {n : ℕ} (c : Cell n) (e : Edge n) :
    e ∈ cellEdges c ↔ source e ∈ cellVertices c ∧ target e ∈ cellVertices c := by
  constructor
  · intro he
    rcases he with he | he | he | he <;> subst e <;>
      simp [mem_cellVertices, source, target]
  · intro he
    rcases e with ⟨i,j⟩ | ⟨i,j⟩
    · have hs := (mem_cellVertices c (source (.inl (i,j)))).1 he.1
      have ht := (mem_cellVertices c (target (.inl (i,j)))).1 he.2
      simp only [source, target, Fin.val_castSucc, Fin.val_succ] at hs ht
      have hi : i = c.1 := Fin.ext (by omega)
      rcases hs.2 with hj | hj
      · exact Or.inl (congrArg Sum.inl (Prod.ext hi (Fin.ext hj)))
      · exact Or.inr (Or.inl (congrArg Sum.inl (Prod.ext hi (Fin.ext hj))))
    · have hs := (mem_cellVertices c (source (.inr (i,j)))).1 he.1
      have ht := (mem_cellVertices c (target (.inr (i,j)))).1 he.2
      simp only [source, target, Fin.val_castSucc, Fin.val_succ] at hs ht
      have hj : j = c.2 := Fin.ext (by omega)
      rcases hs.1 with hi | hi
      · exact Or.inr (Or.inr (Or.inl (congrArg Sum.inr (Prod.ext (Fin.ext hi) hj))))
      · exact Or.inr (Or.inr (Or.inr (congrArg Sum.inr (Prod.ext (Fin.ext hi) hj))))

theorem mem_outerEdges_iff {n : ℕ} (hn : 2 ≤ n) (e : Edge n) :
    e ∈ outerEdges ↔ source e ∈ outerVertices ∧ target e ∈ outerVertices := by
  rcases e with ⟨i,j⟩ | ⟨i,j⟩ <;>
    simp only [outerEdges, outerVertices, mem_ofPred_eq, source, target,
      Fin.val_castSucc, Fin.val_succ]
  · have hi := i.isLt
    omega
  · have hj := j.isLt
    omega

/-- An edge outside an induced face cycle has an endpoint outside that cycle. -/
theorem noncell_edge_endpoint {n : ℕ} (c : Cell n) {e : Edge n}
    (he : e ∉ cellEdges c) : source e ∉ cellVertices c ∨ target e ∉ cellVertices c := by
  exact not_and_or.mp (fun h => he ((mem_cellEdges_iff c e).2 h))

theorem nonouter_edge_endpoint {n : ℕ} (hn : 2 ≤ n) {e : Edge n}
    (he : e ∉ outerEdges) : source e ∉ outerVertices ∨ target e ∉ outerVertices := by
  exact not_and_or.mp (fun h => he ((mem_outerEdges_iff hn e).2 h))

end CriticalFK.F06.Grid
