import CriticalFK.F01CornerFibers
import CriticalFK.F01ConeAngles

/-! The finite collection of corner sectors and its maps to the surface and plane. -/

noncomputable section
open Set Metric

namespace CriticalFK.F01

def coneTriangle (ρ : ℝ) (hρ : ρ ≤ 1 / 2) (j : Fin 3) (z : WedgeDisk ρ) : Triangle :=
  (sideReparam j).symm ((cornerSliceEquiv ρ hρ).symm z).val

theorem coneTriangle_continuous (ρ : ℝ) (hρ : ρ ≤ 1 / 2) (j : Fin 3) :
    Continuous (coneTriangle ρ hρ j) :=
  (sideReparam j).symm.continuous.comp
    (continuous_subtype_val.comp (cornerSliceEquiv ρ hρ).symm.continuous)

theorem coneTriangle_coord (ρ : ℝ) (hρ : ρ ≤ 1 / 2) (j : Fin 3) (z : WedgeDisk ρ) :
    triangleCoord (sideReparam j (coneTriangle ρ hρ j z)) = z.val := by
  change triangleCoord (sideReparam j ((sideReparam j).symm _)) = _
  rw [(sideReparam j).apply_symm_apply]
  exact congrArg Subtype.val ((cornerSliceEquiv ρ hρ).apply_symm_apply z)

theorem coneTriangle_near (ρ : ℝ) (hρ : ρ ≤ 1 / 2) (j : Fin 3) (z : WedgeDisk ρ) :
    ‖triangleCoord (sideReparam j (coneTriangle ρ hρ j z))‖ ≤ ρ := by
  rw [coneTriangle_coord]
  exact mem_closedBall_zero_iff.mp z.property.2

theorem coneTriangle_zero (ρ : ℝ) (hρ : ρ ≤ 1 / 2) (j : Fin 3)
    (z : WedgeDisk ρ) (hz : z.val = 0) : coneTriangle ρ hρ j z = corner j := by
  apply (sideReparam j).injective
  apply triangleCoord_injective
  rw [coneTriangle_coord, hz, sideReparam_corner_self, triangleCoord_corner_zero]

theorem coneTriangle_real (ρ : ℝ) (hρ : ρ ≤ 1 / 2) (j : Fin 3)
    (z : WedgeDisk ρ) (t : Interval) (hz : z.val = (t.val : ℂ)) :
    coneTriangle ρ hρ j z = edge j t := by
  apply (sideReparam j).injective
  apply triangleCoord_injective
  rw [coneTriangle_coord, triangleCoord_sideReparam_edge, hz]

theorem coneTriangle_incoming (ρ : ℝ) (hρ : ρ ≤ 1 / 2) (j : Fin 3)
    (z : WedgeDisk ρ) (t : Interval) (hz : z.val = omega * (t.val : ℂ)) :
    coneTriangle ρ hρ (j + 1) z = edge j (reverseParam t) := by
  apply (sideReparam (j + 1)).injective
  apply triangleCoord_injective
  rw [coneTriangle_coord, incoming_sideCoord, hz]

namespace SidePairing
variable {n : ℕ} (P : SidePairing n)

def coneFaceMap (s : Fin n × Fin 3) (ρ : ℝ) (hρ : ρ ≤ 1 / 2)
    (x : Fin (P.vertexDegree s) × WedgeDisk ρ) : P.Space :=
  P.face (P.vertexCorner s x.1).1
    (coneTriangle ρ hρ (P.vertexCorner s x.1).2 x.2)

theorem coneFaceMap_zero (s : Fin n × Fin 3) (ρ : ℝ) (hρ : ρ ≤ 1 / 2)
    (x : Fin (P.vertexDegree s) × WedgeDisk ρ) (hx : x.2.val = 0) :
    P.coneFaceMap s ρ hρ x = P.vertexMap s := by
  unfold coneFaceMap
  rw [coneTriangle_zero ρ hρ _ _ hx]
  exact P.vertexMap_vertexCorner s x.1

theorem coneFaceMap_mem_vertices_iff (s : Fin n × Fin 3) (ρ : ℝ) (hρ : ρ ≤ 1 / 2)
    (x : Fin (P.vertexDegree s) × WedgeDisk ρ) :
    P.coneFaceMap s ρ hρ x ∈ P.vertices ↔ x.2.val = 0 := by
  constructor
  · intro hx
    have hc := (P.face_mem_vertices_iff _ _).mp hx
    have he := near_corner_isCorner (by linarith : ρ < 1)
      (coneTriangle_near ρ hρ (P.vertexCorner s x.1).2 x.2) hc
    have hz := coneTriangle_coord ρ hρ (P.vertexCorner s x.1).2 x.2
    rw [he, sideReparam_corner_self, triangleCoord_corner_zero] at hz
    exact hz.symm
  · intro hx
    rw [P.coneFaceMap_zero s ρ hρ x hx]
    exact P.face_corner_mem_vertices _ _

theorem coneFaceMap_continuous (s : Fin n × Fin 3) (ρ : ℝ) (hρ : ρ ≤ 1 / 2) :
    Continuous (P.coneFaceMap s ρ hρ) := by
  apply continuous_prod_of_discrete_left.mpr
  intro k
  exact (P.face_continuous (P.vertexCorner s k).1).comp
    (coneTriangle_continuous ρ hρ (P.vertexCorner s k).2)

def conePlaneMap (s : Fin n × Fin 3) (ρ : ℝ)
    (x : Fin (P.vertexDegree s) × WedgeDisk ρ) : ℂ :=
  conePower (P.vertexDegree s) x.1.val x.2.val

theorem conePlaneMap_continuous (s : Fin n × Fin 3) (ρ : ℝ) :
    Continuous (P.conePlaneMap s ρ) := by
  apply continuous_prod_of_discrete_left.mpr
  intro k
  apply continuous_iff_continuousAt.mpr
  intro z
  exact (continuousAt_conePower (P.vertexDegree_pos s) k.val z.property.1).comp
    continuous_subtype_val.continuousAt

theorem conePlaneMap_eq_of_face_eq (s : Fin n × Fin 3) {ρ : ℝ} (hρ : 2 * ρ < 1)
    (x y : Fin (P.vertexDegree s) × WedgeDisk ρ)
    (he : P.coneFaceMap s ρ (by linarith) x = P.coneFaceMap s ρ (by linarith) y) :
    P.conePlaneMap s ρ x = P.conePlaneMap s ρ y := by
  have hhalf : ρ ≤ 1 / 2 := by linarith
  by_cases hx : x.2.val = 0
  · have hy : y.2.val = 0 := by
      apply (P.coneFaceMap_mem_vertices_iff s ρ hhalf y).mp
      rw [← he]
      exact (P.coneFaceMap_mem_vertices_iff s ρ hhalf x).mpr hx
    simp only [conePlaneMap, hx, hy, conePower_zero (P.vertexDegree_pos s)]
  have hreg := near_corner_regular (by linarith : ρ < 1)
    (coneTriangle_near ρ hhalf (P.vertexCorner s x.1).2 x.2)
    (by simpa only [coneTriangle_coord] using hx)
  rcases P.corner_face_eq hρ (coneTriangle_near ρ hhalf _ x.2)
      (coneTriangle_near ρ hhalf _ y.2) hreg he with h | h | h
  · have hk := P.vertexCorner_injective s h.1
    have hz : x.2.val = y.2.val := by
      rw [← coneTriangle_coord ρ hhalf (P.vertexCorner s x.1).2 x.2,
        h.2, hk, coneTriangle_coord]
    simp only [conePlaneMap, hk, hz]
  · have hk : y.1 = P.nextVertexIndex s x.1 :=
      P.vertexCorner_injective s (h.1.trans (P.vertexCorner_next s x.1).symm)
    obtain ⟨t, hp, hq⟩ := h.2
    change conePower _ _ _ = conePower _ _ _
    rw [← coneTriangle_coord ρ hhalf (P.vertexCorner s x.1).2 x.2, hp,
      ← coneTriangle_coord ρ hhalf (P.vertexCorner s y.1).2 y.2, hq, hk]
    exact (P.conePower_paired_ray s x.1 t).symm
  · have hk : x.1 = P.nextVertexIndex s y.1 :=
      P.vertexCorner_injective s (h.1.trans (P.vertexCorner_next s y.1).symm)
    obtain ⟨t, hq, hp⟩ := h.2
    change conePower _ _ _ = conePower _ _ _
    rw [← coneTriangle_coord ρ hhalf (P.vertexCorner s x.1).2 x.2, hp,
      ← coneTriangle_coord ρ hhalf (P.vertexCorner s y.1).2 y.2, hq, hk]
    exact P.conePower_paired_ray s y.1 t

theorem coneFaceMap_ray (s : Fin n × Fin 3) (ρ : ℝ) (hρ : ρ ≤ 1 / 2)
    (k : Fin (P.vertexDegree s)) (z w : WedgeDisk ρ)
    (hz : z.val = omega * w.val) (hw : w.val.arg = 0) :
    P.coneFaceMap s ρ hρ (P.nextVertexIndex s k, z) =
      P.coneFaceMap s ρ hρ (k, w) := by
  let t : Interval := ⟨‖w.val‖, norm_nonneg _, by
    have := mem_closedBall_zero_iff.mp w.property.2
    linarith⟩
  have hw' : w.val = (t.val : ℂ) := eq_real_norm_of_arg_zero hw
  have hz' : z.val = omega * (t.val : ℂ) := by rw [hz, hw']
  unfold coneFaceMap
  simp only [P.vertexCorner_next, P.vertexPerm_apply]
  rw [coneTriangle_incoming ρ hρ _ z t hz', coneTriangle_real ρ hρ _ w t hw']
  exact (P.paired_edges_eq (P.vertexCorner s k) t).symm

theorem coneFaceMap_eq_of_plane_eq (s : Fin n × Fin 3) (ρ : ℝ) (hρ : ρ ≤ 1 / 2)
    (x y : Fin (P.vertexDegree s) × WedgeDisk ρ)
    (he : P.conePlaneMap s ρ x = P.conePlaneMap s ρ y) :
    P.coneFaceMap s ρ hρ x = P.coneFaceMap s ρ hρ y := by
  change conePower _ _ _ = conePower _ _ _ at he
  by_cases hx : x.2.val = 0
  · have hy : y.2.val = 0 := by
      apply (conePower_eq_zero_iff (P.vertexDegree_pos s) y.1.val y.2.val).mp
      rw [← he, hx, conePower_zero (P.vertexDegree_pos s)]
    rw [P.coneFaceMap_zero s ρ hρ x hx, P.coneFaceMap_zero s ρ hρ y hy]
  have hy : y.2.val ≠ 0 := by
    intro hy
    apply hx
    apply (conePower_eq_zero_iff (P.vertexDegree_pos s) x.1.val x.2.val).mp
    rw [he, hy, conePower_zero (P.vertexDegree_pos s)]
  rcases conePower_fiber (P.vertexDegree_pos s) x.1 y.1 x.2.property.1 y.2.property.1
      hx hy he with h | h | h
  · have hxy : x = y := Prod.ext h.1 (Subtype.ext h.2)
    rw [hxy]
  · have hk : x.1 = P.nextVertexIndex s y.1 := Fin.ext h.1
    have hxy : x = (P.nextVertexIndex s y.1, x.2) := Prod.ext hk rfl
    rw [hxy]
    exact P.coneFaceMap_ray s ρ hρ y.1 x.2 y.2 h.2.1 h.2.2
  · have hk : y.1 = P.nextVertexIndex s x.1 := Fin.ext h.1
    have hxy : y = (P.nextVertexIndex s x.1, y.2) := Prod.ext hk rfl
    rw [hxy]
    exact (P.coneFaceMap_ray s ρ hρ x.1 y.2 x.2 h.2.1 h.2.2).symm

theorem coneMap_fibers (s : Fin n × Fin 3) {ρ : ℝ} (hρ : 2 * ρ < 1)
    (x y : Fin (P.vertexDegree s) × WedgeDisk ρ) :
    P.coneFaceMap s ρ (by linarith) x = P.coneFaceMap s ρ (by linarith) y ↔
      P.conePlaneMap s ρ x = P.conePlaneMap s ρ y :=
  ⟨P.conePlaneMap_eq_of_face_eq s hρ x y,
    P.coneFaceMap_eq_of_plane_eq s ρ (by linarith) x y⟩

end SidePairing
end CriticalFK.F01
