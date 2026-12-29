import CriticalFK.F01ConeDisk
import CriticalFK.F01Invariance
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-! Actual open disk charts at all quotient vertices, with explicit power formulas. -/

noncomputable section
open Set Metric Topology
open IGBlueprint (Sph)

namespace CriticalFK.F01.SidePairing
variable {n : ℕ} (P : SidePairing n)

abbrev VertexDisk (s : Fin n × Fin 3) := ball (0 : ℂ) (P.coneRadius s (1 / 4))

instance (s : Fin n × Fin 3) : Nonempty (P.VertexDisk s) :=
  ⟨⟨0, by
    rw [mem_ball_zero_iff, norm_zero]
    exact P.coneRadius_pos s (by norm_num)⟩⟩

def vertexParam (s : Fin n × Fin 3) : C(P.VertexDisk s, P.Space) :=
  P.coneOpenMap s (1 / 4) (by norm_num) (by norm_num)

theorem vertexParam_injective (s : Fin n × Fin 3) : Function.Injective (P.vertexParam s) :=
  P.coneOpenMap_injective s (by norm_num) (by norm_num)

theorem vertexParam_zero (s : Fin n × Fin 3) (z : P.VertexDisk s) (hz : z.val = 0) :
    P.vertexParam s z = P.vertexMap s := P.coneOpenMap_zero s (by norm_num) (by norm_num) z hz

variable (S : P.Space ≃ₜ Sph)

include S in
theorem vertexParam_openEmbedding (s : Fin n × Fin 3) : IsOpenEmbedding (P.vertexParam s) :=
  openEmbedding_into_spherical_space S isOpen_ball (P.vertexParam s).continuous
    (P.vertexParam_injective s)

def vertexParamChart (s : Fin n × Fin 3) : OpenPartialHomeomorph (P.VertexDisk s) P.Space :=
  (P.vertexParam_openEmbedding S s).toOpenPartialHomeomorph (P.vertexParam s)

def vertexCoordChart (s : Fin n × Fin 3) : OpenPartialHomeomorph (P.VertexDisk s) ℂ :=
  isOpen_ball.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val

def vertexChart (s : Fin n × Fin 3) : OpenPartialHomeomorph P.Space ℂ :=
  (P.vertexParamChart S s).symm.trans (P.vertexCoordChart s)

theorem vertexChart_source (s : Fin n × Fin 3) :
    (P.vertexChart S s).source = range (P.vertexParam s) := by
  simp [vertexChart, vertexParamChart, vertexCoordChart, VertexDisk]

theorem vertexChart_target (s : Fin n × Fin 3) :
    (P.vertexChart S s).target = P.VertexDisk s := by
  ext z
  simp [vertexChart, vertexParamChart, vertexCoordChart, VertexDisk]

theorem vertexChart_apply_vertexParam (s : Fin n × Fin 3) (z : P.VertexDisk s) :
    P.vertexChart S s (P.vertexParam s z) = z.val := by
  change ((P.vertexParamChart S s).symm (P.vertexParam s z)).val = z.val
  unfold vertexParamChart
  rw [IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]

theorem vertex_mem_vertexChart (s : Fin n × Fin 3) :
    P.vertexMap s ∈ (P.vertexChart S s).source := by
  rw [P.vertexChart_source]
  let z : P.VertexDisk s := ⟨0, by
    rw [mem_ball_zero_iff, norm_zero]
    exact P.coneRadius_pos s (by norm_num)⟩
  exact ⟨z, P.vertexParam_zero s z rfl⟩

theorem vertexChart_vertex (s : Fin n × Fin 3) : P.vertexChart S s (P.vertexMap s) = 0 := by
  let z : P.VertexDisk s := ⟨0, by
    rw [mem_ball_zero_iff, norm_zero]
    exact P.coneRadius_pos s (by norm_num)⟩
  rw [← P.vertexParam_zero s z rfl, P.vertexChart_apply_vertexParam]

/-- On each incident face, the vertex chart is the explicit power coordinate. -/
theorem vertexChart_face (s : Fin n × Fin 3) (k : Fin (P.vertexDegree s))
    (p : Triangle) (hp : ‖triangleCoord (sideReparam (P.vertexCorner s k).2 p)‖ < 1 / 4) :
    P.face (P.vertexCorner s k).1 p ∈ (P.vertexChart S s).source ∧
      P.vertexChart S s (P.face (P.vertexCorner s k).1 p) =
        conePower (P.vertexDegree s) k.val (triangleCoord (sideReparam (P.vertexCorner s k).2 p)) := by
  let w : WedgeDisk (1 / 4) :=
    ⟨triangleCoord (sideReparam (P.vertexCorner s k).2 p), triangleCoord_mem_wedge _,
      mem_closedBall_zero_iff.mpr hp.le⟩
  have hpow : conePower (P.vertexDegree s) k.val w.val ∈ P.VertexDisk s := by
    rw [mem_ball_zero_iff, norm_conePower]
    exact Real.rpow_lt_rpow (norm_nonneg _) hp (coneExponent_pos (P.vertexDegree_pos s))
  let z : P.VertexDisk s := ⟨conePower (P.vertexDegree s) k.val w.val, hpow⟩
  have htriangle : coneTriangle (1 / 4) (by norm_num) (P.vertexCorner s k).2 w = p := by
    apply (sideReparam (P.vertexCorner s k).2).injective
    apply triangleCoord_injective
    exact coneTriangle_coord (1 / 4) (by norm_num) (P.vertexCorner s k).2 w
  have he : P.vertexParam s z = P.face (P.vertexCorner s k).1 p := by
    change P.coneClosedMap s (1 / 4) (by norm_num) (by norm_num)
      (P.coneDiskMap s (1 / 4) (k, w)) = _
    rw [P.coneClosedMap_diskMap]
    change P.face _ (coneTriangle _ _ _ w) = _
    rw [htriangle]
  constructor
  · rw [P.vertexChart_source]
    exact ⟨z, he⟩
  · rw [← he, P.vertexChart_apply_vertexParam]

end CriticalFK.F01.SidePairing

namespace CriticalFK.F01

theorem exists_vertexChart {n : ℕ} (P : SidePairing n)
    (hSphere : Nonempty (P.Space ≃ₜ Sph)) (s : Fin n × Fin 3) :
    ∃ e : OpenPartialHomeomorph P.Space ℂ,
      P.vertexMap s ∈ e.source ∧ e (P.vertexMap s) = 0 ∧
      ∀ (k : Fin (P.vertexDegree s)) (p : Triangle),
        ‖triangleCoord (sideReparam (P.vertexCorner s k).2 p)‖ < 1 / 4 →
        P.face (P.vertexCorner s k).1 p ∈ e.source ∧
          e (P.face (P.vertexCorner s k).1 p) =
            conePower (P.vertexDegree s) k.val
              (triangleCoord (sideReparam (P.vertexCorner s k).2 p)) := by
  obtain ⟨S⟩ := hSphere
  exact ⟨P.vertexChart S s, P.vertex_mem_vertexChart S s, P.vertexChart_vertex S s,
    P.vertexChart_face S s⟩

end CriticalFK.F01
