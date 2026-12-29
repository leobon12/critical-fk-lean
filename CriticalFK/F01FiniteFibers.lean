import CriticalFK.F01LocalDescent
import CriticalFK.F01VertexLinks

/-! Every fibre of the finite triangle presentation is finite. -/

noncomputable section
open Set

namespace CriticalFK.F01.SidePairing
variable {n : ℕ} (P : SidePairing n)

theorem faceProjection_fiber_finite (x : P.Space) :
    {q : Fin n × Triangle | P.faceProjection q = x}.Finite := by
  obtain ⟨i, p, rfl⟩ := P.faces_cover x
  by_cases hc : IsCorner p
  · apply (finite_range (@cornerPoint n)).subset
    intro q hq
    have hcorner : IsCorner q.2 :=
      (P.eqv_corner_iff (Quotient.exact hq)).mpr hc
    obtain ⟨j, hj⟩ := hcorner
    exact ⟨(q.1, j), Prod.ext rfl hj.symm⟩
  by_cases hi : IsInterior p
  · apply (finite_singleton (i, p)).subset
    intro q hq
    have he := (P.face_eq_iff_of_interior hi).mp hq.symm
    exact Prod.ext he.1.symm he.2.symm
  obtain ⟨j, t, rfl⟩ := exists_edge_of_not_interior hi
  let y : Fin n × Triangle :=
    ((P.pair (i, j)).1, edge (P.pair (i, j)).2 (reverseParam t))
  apply ((finite_singleton y).insert (i, edge j t)).subset
  intro q hq
  rcases (P.face_eq_iff_of_regular hc).mp hq.symm with he | he
  · exact Or.inl he.symm
  · obtain ⟨a, u, hx, hy⟩ := he
    obtain ⟨hside, hparam⟩ := edge_rep_unique (Prod.mk.inj hx).2 hc
    have ha : a = (i, j) := Prod.ext (Prod.mk.inj hx).1.symm hside.symm
    rw [ha, ← hparam] at hy
    exact Or.inr hy

end CriticalFK.F01.SidePairing
