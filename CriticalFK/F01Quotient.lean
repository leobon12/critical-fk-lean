import CriticalFK.F01Geometry
import Mathlib.Topology.Instances.Real.Lemmas

/-! Basic properties of the literal triangle quotient, independent of uniformization. -/

noncomputable section
open Set Topology

namespace CriticalFK.F01

theorem isClosed_triangleSet : IsClosed triangleSet :=
  (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le (continuous_fst.add continuous_snd) continuous_const))

theorem isCompact_triangleSet : IsCompact triangleSet := by
  apply (isCompact_Icc : IsCompact (Icc (0, 0) (1, 1) : Set (ℝ × ℝ))).of_isClosed_subset
    isClosed_triangleSet
  intro p hp
  exact ⟨⟨hp.1, hp.2.1⟩, ⟨by linarith [hp.2.1, hp.2.2], by linarith [hp.1, hp.2.2]⟩⟩

instance : CompactSpace Triangle := isCompact_iff_compactSpace.mp isCompact_triangleSet

theorem reverseParam_involutive : Function.Involutive reverseParam := by
  intro t
  apply Subtype.ext
  simp [reverseParam]

/-- A concrete nonempty pairing: two triangles, with all three sides paired.
The reversal of the side parameter is supplied by `SidePairing.Rel`. -/
def twoTrianglePairing : SidePairing 2 where
  pair s := (1 - s.1, 2 - s.2)
  involutive := by
    rintro ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> rfl
  no_fixed := by
    rintro ⟨i, j⟩ h
    have h' := congrArg Prod.fst h
    fin_cases i <;> norm_num at h'

namespace SidePairing
variable {n : ℕ} (P : SidePairing n)

instance : CompactSpace P.Space := inferInstanceAs (CompactSpace (Quotient P.setoid))

theorem vertices_finite : P.vertices.Finite := Set.finite_range _

theorem face_continuous (i : Fin n) : Continuous (P.face i) :=
  continuous_quotient_mk'.comp (continuous_const.prodMk continuous_id)

theorem faces_cover (x : P.Space) : ∃ i p, P.face i p = x := by
  obtain ⟨⟨i, p⟩, rfl⟩ := Quotient.mk_surjective x
  exact ⟨i, p, rfl⟩

theorem paired_edges_eq (s : Fin n × Fin 3) (t : Interval) :
    P.face s.1 (edge s.2 t) =
      P.face (P.pair s).1 (edge (P.pair s).2 (reverseParam t)) :=
  Quotient.sound (Relation.EqvGen.rel _ _ ⟨s, t, rfl, rfl⟩)

theorem face_corner_mem_vertices (i : Fin n) (j : Fin 3) :
    P.face i (corner j) ∈ P.vertices := ⟨(i, j), rfl⟩

end SidePairing

/-- The empty quotient cannot satisfy the topological sphere hypothesis. -/
theorem no_sphere_zero (P : SidePairing 0) : ¬ Nonempty (P.Space ≃ₜ IGBlueprint.Sph) := by
  rintro ⟨h⟩
  obtain ⟨i, p, hp⟩ := P.faces_cover (h.symm IGBlueprint.pole)
  exact Fin.elim0 i

end CriticalFK.F01
