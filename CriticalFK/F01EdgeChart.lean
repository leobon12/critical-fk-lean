import CriticalFK.F01EdgeMap
import CriticalFK.F01Interior
import CriticalFK.F01Invariance

/-! Flat charts crossing every side interior, including self-paired faces. -/

noncomputable section
open Set Filter Topology
open IGBlueprint (Sph)

namespace CriticalFK.F01

instance : Nonempty edgeDiamond := ⟨⟨(1 / 2 : ℂ), by norm_num [edgeDiamond]⟩⟩

def diamondCoordChart : OpenPartialHomeomorph edgeDiamond ℂ :=
  isOpen_edgeDiamond.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val

namespace SidePairing
variable {n : ℕ} (P : SidePairing n) (S : P.Space ≃ₜ Sph)

include S in
theorem edgeMap_openEmbedding (s : Fin n × Fin 3) : IsOpenEmbedding (P.edgeMap s) :=
  openEmbedding_into_spherical_space S isOpen_edgeDiamond
    (P.edgeMap_continuous s) (P.edgeMap_injective s)

def edgeParamChart (s : Fin n × Fin 3) : OpenPartialHomeomorph edgeDiamond P.Space :=
  (P.edgeMap_openEmbedding S s).toOpenPartialHomeomorph (P.edgeMap s)

def edgeChart (s : Fin n × Fin 3) : OpenPartialHomeomorph P.Space ℂ :=
  (P.edgeParamChart S s).symm.trans diamondCoordChart

theorem edgeChart_source (s : Fin n × Fin 3) :
    (P.edgeChart S s).source = range (P.edgeMap s) := by
  simp [edgeChart, edgeParamChart, diamondCoordChart]

theorem edgeChart_target (s : Fin n × Fin 3) : (P.edgeChart S s).target = edgeDiamond := by
  simp [edgeChart, edgeParamChart, diamondCoordChart]

theorem edgeChart_apply_edgeMap (s : Fin n × Fin 3) (z : edgeDiamond) :
    P.edgeChart S s (P.edgeMap s z) = z.val := by
  change ((P.edgeParamChart S s).symm (P.edgeMap s z)).val = z.val
  unfold edgeParamChart
  rw [IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]

theorem edgeChart_face_left (s : Fin n × Fin 3) (p : Triangle) (hp : SideSector s.2 p) :
    P.face s.1 p ∈ (P.edgeChart S s).source ∧
      P.edgeChart S s (P.face s.1 p) = triangleCoord (sideReparam s.2 p) := by
  let z : edgeDiamond := ⟨triangleCoord (sideReparam s.2 p),
    (triangleCoord_mem_diamond _).mpr hp⟩
  have he : P.edgeMap s z = P.face s.1 p := P.edgeMap_coord_sector s p hp
  constructor
  · rw [P.edgeChart_source]
    exact ⟨z, he⟩
  · rw [← he, P.edgeChart_apply_edgeMap]

theorem edgeChart_face_right (s : Fin n × Fin 3) (p : Triangle)
    (hp : SideSector (P.pair s).2 p) :
    P.face (P.pair s).1 p ∈ (P.edgeChart S s).source ∧
      P.edgeChart S s (P.face (P.pair s).1 p) =
        1 - triangleCoord (sideReparam (P.pair s).2 p) := by
  let z : edgeDiamond := diamondFlip ⟨triangleCoord (sideReparam (P.pair s).2 p),
    (triangleCoord_mem_diamond _).mpr hp⟩
  have he : P.edgeMap s z = P.face (P.pair s).1 p := P.edgeMap_coord_paired s p hp
  constructor
  · rw [P.edgeChart_source]
    exact ⟨z, he⟩
  · rw [← he, P.edgeChart_apply_edgeMap]
    rfl

theorem edgeChart_flat (s : Fin n × Fin 3) : P.IsFlatChart (P.edgeChart S s) := by
  constructor
  · intro x hx
    rw [P.edgeChart_source] at hx
    obtain ⟨z, rfl⟩ := hx
    exact P.edgeMap_not_vertex s z
  · intro i p hp
    rw [P.edgeChart_source] at hp
    obtain ⟨z, hz⟩ := hp
    rcases P.edgeMap_face_cases s z hz with ⟨hi, hs⟩ | ⟨hi, hs⟩
    · subst i
      obtain ⟨a, b, ha, hab⟩ := sideReparam_affine s.2
      refine ⟨a, b, ha, ?_⟩
      filter_upwards [(isOpen_sideSector s.2).mem_nhds hs] with q hq
      have h := P.edgeChart_face_left S s q hq
      exact ⟨h.1, h.2.trans (hab q)⟩
    · subst i
      obtain ⟨a, b, ha, hab⟩ := sideReparam_affine (P.pair s).2
      refine ⟨-a, 1 - b, by simpa using ha, ?_⟩
      filter_upwards [(isOpen_sideSector (P.pair s).2).mem_nhds hs] with q hq
      have h := P.edgeChart_face_right S s q hq
      refine ⟨h.1, ?_⟩
      rw [h.2, hab]
      ring

end SidePairing

theorem exists_flatChart {n : ℕ} (P : SidePairing n)
    (hSphere : Nonempty (P.Space ≃ₜ Sph)) (x : P.Space) (hx : x ∉ P.vertices) :
    ∃ e : OpenPartialHomeomorph P.Space ℂ, P.IsFlatChart e ∧ x ∈ e.source := by
  obtain ⟨S⟩ := hSphere
  obtain ⟨i, p, rfl⟩ := P.faces_cover x
  by_cases hp : IsInterior p
  · exact ⟨P.interiorChart i, P.interiorChart_flat i, P.face_mem_interiorChart i hp⟩
  obtain ⟨j, t, rfl⟩ := exists_edge_of_not_interior hp
  have ht := (edge_isCorner_iff j t).not.mp ((P.face_mem_vertices_iff i _).not.mp hx)
  have hs : SideSector j (edge j t) := (sideSector_edge_iff j t).mpr
    ⟨lt_of_le_of_ne t.property.1 (Ne.symm (fun h => ht (Or.inl h))),
      lt_of_le_of_ne t.property.2 (fun h => ht (Or.inr h))⟩
  exact ⟨P.edgeChart S (i, j), P.edgeChart_flat S (i, j),
    (P.edgeChart_face_left S (i, j) _ hs).1⟩

end CriticalFK.F01
