import CriticalFK.F01ConeMap
import CriticalFK.F01ConeSurject
import Mathlib.Topology.ContinuousMap.Basic

/-! Descending the finite sector maps to a continuous injective map of a closed disk. -/

noncomputable section
open Set Metric Topology

namespace CriticalFK.F01.SidePairing
variable {n : ℕ} (P : SidePairing n)

def coneRadius (s : Fin n × Fin 3) (ρ : ℝ) : ℝ := ρ ^ coneExponent (P.vertexDegree s)

theorem coneRadius_pos (s : Fin n × Fin 3) {ρ : ℝ} (hρ : 0 < ρ) :
    0 < P.coneRadius s ρ := Real.rpow_pos_of_pos hρ _

def coneDiskMap (s : Fin n × Fin 3) (ρ : ℝ) :
    C(Fin (P.vertexDegree s) × WedgeDisk ρ, closedBall (0 : ℂ) (P.coneRadius s ρ)) where
  toFun x := ⟨P.conePlaneMap s ρ x, conePower_mem_disk (P.vertexDegree_pos s) x.1.val x.2⟩
  continuous_toFun := (P.conePlaneMap_continuous s ρ).subtype_mk _

theorem coneDiskMap_surjective (s : Fin n × Fin 3) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Function.Surjective (P.coneDiskMap s ρ) := by
  intro ζ
  obtain ⟨k, z, hz⟩ := exists_conePower_preimage_disk (P.vertexDegree_pos s) hρ ζ.val
    (mem_closedBall_zero_iff.mp ζ.property)
  exact ⟨(k, z), Subtype.ext hz⟩

theorem coneDiskMap_quotient (s : Fin n × Fin 3) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    IsQuotientMap (P.coneDiskMap s ρ) := by
  let : CompactSpace (WedgeDisk ρ) := isCompact_iff_compactSpace.mp (isCompact_wedgeDisk ρ)
  exact (P.coneDiskMap s ρ).continuous.isClosedMap.isQuotientMap
    (P.coneDiskMap s ρ).continuous (P.coneDiskMap_surjective s hρ)

def coneClosedMap (s : Fin n × Fin 3) (ρ : ℝ) (hρ : 0 ≤ ρ) (hhalf : ρ ≤ 1 / 2) :
    C(closedBall (0 : ℂ) (P.coneRadius s ρ), P.Space) :=
  (P.coneDiskMap_quotient s hρ).lift
    ⟨P.coneFaceMap s ρ hhalf, P.coneFaceMap_continuous s ρ hhalf⟩
    (fun x y h => P.coneFaceMap_eq_of_plane_eq s ρ hhalf x y (congrArg Subtype.val h))

theorem coneClosedMap_diskMap (s : Fin n × Fin 3) (ρ : ℝ)
    (hρ : 0 ≤ ρ) (hhalf : ρ ≤ 1 / 2) (x : Fin (P.vertexDegree s) × WedgeDisk ρ) :
    P.coneClosedMap s ρ hρ hhalf (P.coneDiskMap s ρ x) = P.coneFaceMap s ρ hhalf x := by
  exact ContinuousMap.congr_fun ((P.coneDiskMap_quotient s hρ).lift_comp
    ⟨P.coneFaceMap s ρ hhalf, P.coneFaceMap_continuous s ρ hhalf⟩
    (fun x y h => P.coneFaceMap_eq_of_plane_eq s ρ hhalf x y (congrArg Subtype.val h))) x

theorem coneClosedMap_injective (s : Fin n × Fin 3) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hsmall : 2 * ρ < 1) : Function.Injective (P.coneClosedMap s ρ hρ (by linarith)) := by
  intro ζ η he
  obtain ⟨x, rfl⟩ := P.coneDiskMap_surjective s hρ ζ
  obtain ⟨y, rfl⟩ := P.coneDiskMap_surjective s hρ η
  apply Subtype.ext
  apply P.conePlaneMap_eq_of_face_eq s hsmall x y
  simpa only [P.coneClosedMap_diskMap] using he

theorem coneClosedMap_zero (s : Fin n × Fin 3) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hhalf : ρ ≤ 1 / 2) (z : closedBall (0 : ℂ) (P.coneRadius s ρ)) (hz : z.val = 0) :
    P.coneClosedMap s ρ hρ hhalf z = P.vertexMap s := by
  obtain ⟨x, rfl⟩ := P.coneDiskMap_surjective s hρ z
  rw [P.coneClosedMap_diskMap]
  apply P.coneFaceMap_zero
  exact (conePower_eq_zero_iff (P.vertexDegree_pos s) x.1.val x.2.val).mp hz

def coneOpenMap (s : Fin n × Fin 3) (ρ : ℝ) (hρ : 0 ≤ ρ) (hhalf : ρ ≤ 1 / 2) :
    C(ball (0 : ℂ) (P.coneRadius s ρ), P.Space) where
  toFun z := P.coneClosedMap s ρ hρ hhalf ⟨z.val, ball_subset_closedBall z.property⟩
  continuous_toFun := (P.coneClosedMap s ρ hρ hhalf).continuous.comp
    (continuous_subtype_val.subtype_mk _)

theorem coneOpenMap_injective (s : Fin n × Fin 3) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hsmall : 2 * ρ < 1) : Function.Injective (P.coneOpenMap s ρ hρ (by linarith)) := by
  intro z w h
  have he := P.coneClosedMap_injective s hρ hsmall h
  have hv : z.val = w.val := congrArg
    (fun t : closedBall (0 : ℂ) (P.coneRadius s ρ) => t.val) he
  exact Subtype.ext hv

theorem coneOpenMap_zero (s : Fin n × Fin 3) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hhalf : ρ ≤ 1 / 2) (z : ball (0 : ℂ) (P.coneRadius s ρ)) (hz : z.val = 0) :
    P.coneOpenMap s ρ hρ hhalf z = P.vertexMap s :=
  P.coneClosedMap_zero s hρ hhalf _ hz

end CriticalFK.F01.SidePairing
